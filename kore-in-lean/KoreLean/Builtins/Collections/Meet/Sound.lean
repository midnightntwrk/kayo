import KoreLean.Builtins.Collections.Meet.Splits
import KoreLean.Proofs.Sorting

/-! kk:t34 [ruling.kore] (2)(a)-(c) at one collection sort. Every element
    is a finite collection of elements of the element sorts, and two
    presentations are one element exactly where they have the same entries. -/

namespace KoreLean.Builtin.Collections.Meet

/-- A closed presentation whose written entries each have one value. -/
structure Reading (M : Model) (ρ : Valuation M) (f : Shape) (v : Pat → M.Val)
    (rows : Rows Pat) : Prop where
  entry : ∀ e ∈ rows, (∀ z, M.denotes ρ e.1 z ↔ v e.1 = z) ∧
    (∀ z, M.denotes ρ e.2 z ↔ v e.2 = z) ∧ Entry M f (v e.1, v e.2) ∧
    (f.kind ≠ .map → e.1 = e.2)
  valid : Valid f.kind (liftRows v rows)

def Joint (M : Model) (ρ : Valuation M) (σ : Solution) : Prop :=
  ∀ g ∈ σ, ∃ a, M.denotes ρ g.2.1 a ∧ M.denotes ρ g.2.2 a

variable {M : Model} {ρ : Valuation M} {f : Shape} {v : Pat → M.Val} {rows : Rows Pat}

theorem valid_perm {α : Type} {k : Kind} {xs ys : Rows α} (ok : Valid k xs)
    (perm : xs.Perm ys) : Valid k ys :=
  ok.elim Or.inl fun distinct => .inr ((perm.map Prod.fst).nodup_iff.mp distinct)

theorem Good.append {xs ys : Rows M.Val} (a : Good M f xs) (b : Good M f ys)
    (ok : Valid f.kind (xs ++ ys)) : Good M f (xs ++ ys) :=
  ⟨fun e he => (List.mem_append.mp he).elim (a.1 e) (b.1 e), ok⟩

theorem Good.perm {xs ys : Rows M.Val} (a : Good M f xs) (perm : xs.Perm ys) :
    Good M f ys :=
  ⟨fun e he => a.1 e (perm.mem_iff.mpr he), valid_perm a.2 perm⟩

theorem Good.nil : Good M f ([] : Rows M.Val) :=
  ⟨fun _ h => (nomatch h), .inr List.nodup_nil⟩

theorem Reading.good (r : Reading M ρ f v rows) : Good M f (liftRows v rows) := by
  refine ⟨?_, r.valid⟩
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact (r.entry p hp).2.2.1

theorem Reading.sub (r : Reading M ρ f v rows) {part : Rows Pat}
    (inside : ∀ e ∈ part, e ∈ rows) (valid : Valid f.kind (liftRows v part)) :
    Reading M ρ f v part :=
  ⟨fun e he => r.entry e (inside e he), valid⟩

theorem entries_nodup {α : Type} {xs : Rows α} (keys : (xs.map Prod.fst).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at keys
    rw [List.nodup_cons]
    exact ⟨fun h => keys.1 (List.mem_map.mpr ⟨x, h, rfl⟩), ih keys.2⟩

theorem solve_unit (f : Shape) (n : Nat) (h : Head) (rows : Rows Pat) :
    f.solve (n + 1) (.app h []) rows =
      if h = f.roles.unit then (if rows.isEmpty then [[]] else [])
      else f.leaf (.app h []) rows := rfl

theorem solve_elem (f : Shape) (n : Nat) (h : Head) (e : Pat) (rows : Rows Pat) :
    f.solve (n + 1) (.app h [e]) rows =
      if h = f.roles.elem ∧ f.kind ≠ .map then
        match rows with
        | [(g, _)] => [[(f.key, e, g)]]
        | _ => []
      else f.leaf (.app h [e]) rows := rfl

theorem solve_pair (f : Shape) (n : Nat) (h : Head) (a b : Pat) (rows : Rows Pat) :
    f.solve (n + 1) (.app h [a, b]) rows =
      if h = f.roles.concat then
        (splits f.kind rows).flatMap fun pair =>
          (f.solve n a pair.1).flatMap fun left =>
            (f.solve n b pair.2).map fun right => left ++ right
      else if h = f.roles.elem ∧ f.kind = .map then
        match rows with
        | [(g, v)] => [[(f.key, a, g), (f.val, b, v)]]
        | _ => []
      else f.leaf (.app h [a, b]) rows := rfl

namespace Spec

variable (A : Spec M f)

theorem item (r : Reading M ρ f v rows) {e : Pat × Pat} (he : e ∈ rows) (z : M.Val) :
    M.denotes ρ (if f.kind = .map then Pat.app f.roles.elem [e.1,e.2]
      else Pat.app f.roles.elem [e.1]) z ↔ A.pack [(v e.1, v e.2)] = z := by
  obtain ⟨left, right, typed, same⟩ := r.entry e he
  split
  next map =>
    rw [Model.denotes, Model.app_binary, Head.subst_id]
    have second : M.carrier f.val (v e.2) := by
      have h := typed.2
      rwa [ite_eq_left map] at h
    have law := A.binding map _ _ typed.1 second z
    constructor
    · rintro ⟨x, y, hx, hy, rel⟩
      rw [← (left x).mp hx, ← (right y).mp hy] at rel
      exact law.mp rel
    · exact fun h => ⟨_, _, (left _).mpr rfl, (right _).mpr rfl, law.mpr h⟩
  next other =>
    rw [Model.denotes, Model.app_unary, Head.subst_id]
    have law := A.single other _ typed.1 z
    have eq : v e.2 = v e.1 := congrArg v (same other).symm
    rw [eq]
    constructor
    · rintro ⟨x, hx, rel⟩
      rw [← (left x).mp hx] at rel
      exact law.mp rel
    · exact fun h => ⟨_, (left _).mpr rfl, law.mpr h⟩

theorem write (r : Reading M ρ f v rows) (z : M.Val) :
    M.denotes ρ (write f.kind f.roles rows) z ↔ A.pack (liftRows v rows) = z := by
  induction rows generalizing z with
  | nil =>
    rw [Collections.write, Model.denotes, Model.app_nullary, Head.subst_id]
    exact A.unit z
  | cons e rest ih =>
    obtain ⟨p, q⟩ := e
    have first := fun y => A.item (e := (p,q)) r (.head _) y
    cases rest with
    | nil => exact first z
    | cons next more =>
      have parts : Valid f.kind ([(v p, v q)] ++ liftRows v (next :: more)) := r.valid
      have tail : Reading M ρ f v (next :: more) :=
        r.sub (fun e he => .tail _ he) parts.parts.2
      have one : Reading M ρ f v [(p,q)] :=
        r.sub (fun e he => by rw [List.mem_singleton.mp he]; exact .head _) parts.parts.1
      have law := A.join _ _ one.good tail.good z
      change M.denotes ρ (.app f.roles.concat
        [if f.kind = .map then Pat.app f.roles.elem [p,q] else Pat.app f.roles.elem [p],
          Collections.write f.kind f.roles (next :: more)]) z ↔ _
      rw [Model.denotes, Model.app_binary, Head.subst_id]
      constructor
      · rintro ⟨x, y, hx, hy, rel⟩
        rw [← (first x).mp hx, ← (ih tail y).mp hy] at rel
        exact (law.mp rel).2
      · intro h
        exact ⟨_, _, (first _).mpr rfl, (ih tail _).mpr rfl, law.mpr ⟨parts, h⟩⟩

theorem leaf (r : Reading M ρ f v rows) (p : Pat) :
    M.denotes ρ p (A.pack (liftRows v rows)) ↔ ∃ σ ∈ f.leaf p rows, Joint M ρ σ := by
  unfold Shape.leaf
  constructor
  · intro h
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨_, h, (A.write r _).mpr rfl⟩
  · rintro ⟨σ, hσ, joint⟩
    rw [List.mem_singleton.mp hσ] at joint
    obtain ⟨a, ha, hw⟩ := joint _ (List.mem_singleton.mpr rfl)
    rw [(A.write r a).mp hw]
    exact ha

theorem empty_iff (r : Reading M ρ f v rows) :
    A.pack [] = A.pack (liftRows v rows) ↔ rows = [] := by
  constructor
  · intro h
    have perm := (A.faithful _ _ Good.nil r.good h).1
    have eq := List.nil_perm.mp perm
    exact List.map_eq_nil_iff.mp eq
  · rintro rfl
    rfl

theorem singleton_iff (r : Reading M ρ f v rows) {a b : M.Val} (e : Entry M f (a,b)) :
    A.pack [(a,b)] = A.pack (liftRows v rows) ↔
      ∃ p q, rows = [(p,q)] ∧ v p = a ∧ v q = b := by
  have one : Good M f [(a,b)] := by
    refine ⟨?_, by simp [Valid]⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact e
  constructor
  · intro h
    have perm := (A.faithful _ _ one r.good h).1
    have eq := List.singleton_perm.mp perm
    cases rows with
    | nil => simp [liftRows] at eq
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [liftRows, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
          and_true] at eq
        exact ⟨x.1, x.2, rfl, eq.1.symm, eq.2.symm⟩
      | cons _ _ => simp [liftRows] at eq
  · rintro ⟨p, q, rfl, rfl, rfl⟩
    rfl

variable {sig : Signature}

/-- Membership of the presented collection in a pattern, at one valuation,
    is exactly one of the computed solutions. -/
theorem solve (hm : M.Sorted sig) (hρ : ρ.Sorted sig KSort.var)
    (elemP : sig.profile? f.roles.elem = some (f.elemArgs, f.roles.sort))
    (concatP : sig.profile? f.roles.concat =
      some ([f.roles.sort, f.roles.sort], f.roles.sort)) :
    ∀ (n : Nat) (p : Pat) (rows : Rows Pat), Reading M ρ f v rows →
      sig.result? p = some f.roles.sort → p.every (P1.nodeOK sig []) = true →
      (M.denotes ρ p (A.pack (liftRows v rows)) ↔ ∃ σ ∈ f.solve n p rows, Joint M ρ σ) := by
  intro n
  induction n with
  | zero => exact fun p rows r _ _ => A.leaf r p
  | succ n ih =>
    intro p rows r out nodes
    cases p with
    | app h args =>
      obtain ⟨ts, profile, _, typed, kids⟩ := P1.checked_app nodes out
      cases args with
      | nil =>
        rw [solve_unit]
        by_cases head : h = f.roles.unit
        · subst h
          rw [ite_eq_left rfl, Model.denotes, Model.app_nullary, Head.subst_id, A.unit,
            A.empty_iff r]
          constructor
          · rintro rfl
            exact ⟨[], List.mem_singleton.mpr rfl, fun _ h => nomatch h⟩
          · rintro ⟨σ, hσ, _⟩
            cases rows with
            | nil => rfl
            | cons _ _ => exact nomatch hσ
        · rw [ite_eq_right head]
          exact A.leaf r _
      | cons a args =>
        cases args with
        | nil =>
          rw [solve_elem]
          by_cases test : h = f.roles.elem ∧ f.kind ≠ .map
          · rw [ite_eq_left test]
            obtain ⟨rfl, other⟩ := test
            have shape : ts = [f.key] := by
              have eq := (Prod.mk.inj (Option.some.inj (profile.symm.trans elemP))).1
              rw [eq, Shape.elemArgs, ite_eq_right other]
            subst ts
            have sortA := (P1.checked_args_cons typed).1
            have inside := hm.of_every a f.key (kids a (.head _)) sortA ρ hρ
            rw [Model.denotes, Model.app_unary, Head.subst_id]
            constructor
            · rintro ⟨x, hx, rel⟩
              have cx := inside x hx
              have eq := (A.single other x cx _).mp rel
              have entry : Entry M f (x,x) := ⟨cx, by rw [ite_eq_right other]⟩
              obtain ⟨p, q, rfl, hp, _⟩ := (A.singleton_iff r entry).mp eq
              refine ⟨[(f.key, a, p)], List.mem_singleton.mpr rfl, ?_⟩
              intro g hg
              rw [List.mem_singleton.mp hg]
              exact ⟨x, hx, ((r.entry (p,q) (.head _)).1 x).mpr hp⟩
            · rintro ⟨σ, hσ, joint⟩
              cases rows with
              | nil => exact nomatch hσ
              | cons e rest =>
                cases rest with
                | cons _ _ => exact nomatch hσ
                | nil =>
                  obtain ⟨g, g'⟩ := e
                  have shape : σ = [(f.key, a, g)] := List.mem_singleton.mp hσ
                  rw [shape] at joint
                  obtain ⟨x, hx, hg⟩ := joint _ (.head _)
                  obtain ⟨left, _, typedE, same⟩ := r.entry (g,g') (.head _)
                  have eq : g = g' := same other
                  subst g'
                  have value : v g = x := (left x).mp hg
                  subst x
                  exact ⟨v g, hx, (A.single other _ typedE.1 _).mpr rfl⟩
          · rw [ite_eq_right test]
            exact A.leaf r _
        | cons b args =>
          cases args with
          | nil =>
            rw [solve_pair]
            by_cases head : h = f.roles.concat
            · rw [ite_eq_left head]
              subst h
              have shape : ts = [f.roles.sort, f.roles.sort] :=
                (Prod.mk.inj (Option.some.inj (profile.symm.trans concatP))).1
              subst ts
              obtain ⟨sortA, restT⟩ := P1.checked_args_cons typed
              have sortB := (P1.checked_args_cons restT).1
              have kidsA := kids a (.head _)
              have kidsB := kids b (.tail _ (.head _))
              have insideA := hm.of_every a f.roles.sort kidsA sortA ρ hρ
              have insideB := hm.of_every b f.roles.sort kidsB sortB ρ hρ
              rw [Model.denotes, Model.app_binary, Head.subst_id]
              constructor
              · rintro ⟨x, y, hx, hy, rel⟩
                obtain ⟨xs, gx, rfl⟩ := A.generated x (insideA x hx)
                obtain ⟨ys, gy, rfl⟩ := A.generated y (insideB y hy)
                obtain ⟨valid, eq⟩ := (A.join xs ys gx gy _).mp rel
                obtain ⟨perm, same⟩ := A.faithful _ _ (gx.append gy valid) r.good eq
                obtain ⟨pair, mem, pl, pr, exactly⟩ := splits_cover f.kind
                  (fun e : Pat × Pat => (v e.1, v e.2)) rows xs ys perm same
                  (fun other => entries_nodup (r.valid.resolve_left other))
                obtain ⟨split, _⟩ := splits_perm mem
                have r1 : Reading M ρ f v pair.1 :=
                  r.sub (fun e he => split.mem_iff.mp (List.mem_append_left _ he))
                    (valid_perm gx.2 pl.symm)
                have r2 : Reading M ρ f v pair.2 :=
                  r.sub (fun e he => split.mem_iff.mp (List.mem_append_right _ he))
                    (valid_perm gy.2 pr.symm)
                have e1 : A.pack (liftRows v pair.1) = A.pack xs := by
                  by_cases list : f.kind = .list
                  · exact congrArg A.pack (exactly list).1
                  · exact A.permute list _ _ r1.good pl
                have e2 : A.pack (liftRows v pair.2) = A.pack ys := by
                  by_cases list : f.kind = .list
                  · exact congrArg A.pack (exactly list).2
                  · exact A.permute list _ _ r2.good pr
                obtain ⟨σ1, m1, j1⟩ := (ih a pair.1 r1 sortA kidsA).mp (e1 ▸ hx)
                obtain ⟨σ2, m2, j2⟩ := (ih b pair.2 r2 sortB kidsB).mp (e2 ▸ hy)
                refine ⟨σ1 ++ σ2, ?_, ?_⟩
                · exact List.mem_flatMap.mpr ⟨pair, mem,
                    List.mem_flatMap.mpr ⟨σ1, m1, List.mem_map.mpr ⟨σ2, m2, rfl⟩⟩⟩
                · intro g hg
                  exact (List.mem_append.mp hg).elim (j1 g) (j2 g)
              · rintro ⟨σ, hσ, joint⟩
                obtain ⟨pair, mem, inner⟩ := List.mem_flatMap.mp hσ
                obtain ⟨σ1, m1, last⟩ := List.mem_flatMap.mp inner
                obtain ⟨σ2, m2, rfl⟩ := List.mem_map.mp last
                obtain ⟨perm, same⟩ := splits_perm mem
                have lifted : (liftRows v pair.1 ++ liftRows v pair.2).Perm (liftRows v rows) := by
                  have moved := perm.map (fun p : Pat × Pat => (v p.1, v p.2))
                  rwa [List.map_append] at moved
                have valid := valid_perm r.valid lifted.symm
                have r1 : Reading M ρ f v pair.1 :=
                  r.sub (fun e he => perm.mem_iff.mp (List.mem_append_left _ he)) valid.parts.1
                have r2 : Reading M ρ f v pair.2 :=
                  r.sub (fun e he => perm.mem_iff.mp (List.mem_append_right _ he)) valid.parts.2
                have h1 := (ih a pair.1 r1 sortA kidsA).mpr
                  ⟨σ1, m1, fun g hg => joint g (List.mem_append_left _ hg)⟩
                have h2 := (ih b pair.2 r2 sortB kidsB).mpr
                  ⟨σ2, m2, fun g hg => joint g (List.mem_append_right _ hg)⟩
                have eq : A.pack (liftRows v pair.1 ++ liftRows v pair.2) =
                    A.pack (liftRows v rows) := by
                  by_cases list : f.kind = .list
                  · have whole := congrArg (liftRows v) (same list)
                    rw [liftRows, List.map_append] at whole
                    exact congrArg A.pack whole
                  · exact A.permute list _ _ (r1.good.append r2.good valid) lifted
                exact ⟨_, _, h1, h2, (A.join _ _ r1.good r2.good _).mpr ⟨valid, eq⟩⟩
            · rw [ite_eq_right head]
              by_cases test : h = f.roles.elem ∧ f.kind = .map
              · rw [ite_eq_left test]
                obtain ⟨rfl, map⟩ := test
                have shape : ts = [f.key, f.val] := by
                  have eq := (Prod.mk.inj (Option.some.inj (profile.symm.trans elemP))).1
                  rw [eq, Shape.elemArgs, ite_eq_left map]
                subst ts
                obtain ⟨sortA, restT⟩ := P1.checked_args_cons typed
                have sortB := (P1.checked_args_cons restT).1
                have insideA := hm.of_every a f.key (kids a (.head _)) sortA ρ hρ
                have insideB := hm.of_every b f.val (kids b (.tail _ (.head _))) sortB ρ hρ
                rw [Model.denotes, Model.app_binary, Head.subst_id]
                constructor
                · rintro ⟨x, y, hx, hy, rel⟩
                  have cx := insideA x hx
                  have cy := insideB y hy
                  have eq := (A.binding map x y cx cy _).mp rel
                  have entry : Entry M f (x,y) := ⟨cx, by rw [ite_eq_left map]; exact cy⟩
                  obtain ⟨p, q, rfl, hp, hq⟩ := (A.singleton_iff r entry).mp eq
                  obtain ⟨left, right, _, _⟩ := r.entry (p,q) (.head _)
                  refine ⟨[(f.key, a, p), (f.val, b, q)], List.mem_singleton.mpr rfl, ?_⟩
                  intro g hg
                  rcases List.mem_cons.mp hg with rfl | tail
                  · exact ⟨x, hx, (left x).mpr hp⟩
                  · rw [List.mem_singleton.mp tail]
                    exact ⟨y, hy, (right y).mpr hq⟩
                · rintro ⟨σ, hσ, joint⟩
                  cases rows with
                  | nil => exact nomatch hσ
                  | cons e rest =>
                    cases rest with
                    | cons _ _ => exact nomatch hσ
                    | nil =>
                      obtain ⟨g, g'⟩ := e
                      have shape : σ = [(f.key, a, g), (f.val, b, g')] := List.mem_singleton.mp hσ
                      rw [shape] at joint
                      obtain ⟨x, hx, hg⟩ := joint _ (.head _)
                      obtain ⟨y, hy, hg'⟩ := joint _ (.tail _ (.head _))
                      obtain ⟨left, right, typedE, _⟩ := r.entry (g,g') (.head _)
                      have vx : v g = x := (left x).mp hg
                      have vy : v g' = y := (right y).mp hg'
                      subst x
                      subst y
                      have second : M.carrier f.val (v g') := by
                        have h := typedE.2
                        rwa [ite_eq_left map] at h
                      exact ⟨v g, v g', hx, hy, (A.binding map _ _ typedE.1 second _).mpr rfl⟩
              · rw [ite_eq_right test]
                exact A.leaf r _
          | cons _ _ => exact A.leaf r _
    | _ => exact A.leaf r _

end Spec

theorem branch_iff {s : KSort} {source : Pat} (σ : Solution) {z : M.Val}
    (typed : M.denotes ρ source z → M.carrier s z) :
    M.denotes ρ (branch s source σ) z ↔ M.denotes ρ source z ∧ Joint M ρ σ := by
  induction σ with
  | nil => exact ⟨fun h => ⟨h, fun _ h => (nomatch h)⟩, fun h => h.1⟩
  | cons g gs ih =>
    have head : M.denotes ρ (branch s source (g :: gs)) z ↔
        (M.carrier s z ∧ ∃ a, M.denotes ρ g.2.1 a ∧ M.denotes ρ g.2.2 a) ∧
          M.denotes ρ (branch s source gs) z := by
      simp only [branch, goalPat, Model.denotes, Model.denote, Model.binary, Model.testRegion,
        Inhabits, KSort.subst_id]
    rw [head, ih]
    constructor
    · rintro ⟨⟨_, first⟩, src, rest⟩
      exact ⟨src, fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ first) (rest x)⟩
    · rintro ⟨src, all⟩
      exact ⟨⟨typed src, all g (.head _)⟩, src, fun x hx => all x (.tail _ hx)⟩

theorem render_iff {s : KSort} {source : Pat} (sols : List Solution) {z : M.Val}
    (typed : M.denotes ρ source z → M.carrier s z) :
    M.denotes ρ (render s source sols) z ↔
      M.denotes ρ source z ∧ ∃ σ ∈ sols, Joint M ρ σ := by
  induction sols with
  | nil =>
    simp only [render, Model.denotes, Model.denote]
    exact ⟨False.elim, fun h => nomatch h.2.choose_spec.1⟩
  | cons σ rest ih =>
    have head : M.denotes ρ (render s source (σ :: rest)) z ↔
        M.denotes ρ (branch s source σ) z ∨ M.denotes ρ (render s source rest) z := by
      simp only [render, Model.denotes, Model.denote, Model.binary]
    rw [head, ih, branch_iff σ typed]
    constructor
    · rintro (⟨src, joint⟩ | ⟨src, τ, mem, joint⟩)
      · exact ⟨src, σ, .head _, joint⟩
      · exact ⟨src, τ, .tail _ mem, joint⟩
    · rintro ⟨src, τ, mem, joint⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .inl ⟨src, joint⟩
      · exact .inr ⟨src, τ, tail, joint⟩

namespace Spec

/-- The answer of the meet entry, at the written form of the closed side. -/
theorem meet (A : Spec M f) {sig : Signature} (hm : M.Sorted sig) (hρ : ρ.Sorted sig KSort.var)
    (elemP : sig.profile? f.roles.elem = some (f.elemArgs, f.roles.sort))
    (concatP : sig.profile? f.roles.concat =
      some ([f.roles.sort, f.roles.sort], f.roles.sort))
    (r : Reading M ρ f v rows) (n : Nat) {p : Pat}
    (out : sig.result? p = some f.roles.sort) (nodes : p.every (P1.nodeOK sig []) = true)
    (typed : ∀ z, M.denotes ρ (Collections.write f.kind f.roles rows) z → M.carrier f.roles.sort z) :
    SameRegion
      (M.denotes ρ (.app f.roles.concat [.app f.roles.unit [],
        .bin .conj f.roles.sort p (Collections.write f.kind f.roles rows)]))
      (M.denotes ρ (render f.roles.sort (Collections.write f.kind f.roles rows) (f.solve n p rows))) := by
  intro z
  rw [render_iff _ (typed z), A.write r, ← A.solve hm hρ elemP concatP n p rows r out nodes,
    Model.denotes, Model.app_binary, Head.subst_id]
  have both : ∀ y, M.denote KSort.var ρ
      (.bin .conj f.roles.sort p (Collections.write f.kind f.roles rows)) y ↔
      M.denotes ρ p y ∧ A.pack (liftRows v rows) = y := by
    intro y
    rw [← A.write r y]
    simp only [Model.denotes, Model.denote, Model.binary]
  have join := A.join [] (liftRows v rows) Good.nil r.good z
  constructor
  · rintro ⟨x, y, hx, hy, rel⟩
    rw [Model.app_nullary, Head.subst_id, A.unit] at hx
    obtain ⟨hp, rfl⟩ := (both y).mp hy
    rw [← hx] at rel
    have eq := (join.mp rel).2
    exact ⟨eq, eq ▸ hp⟩
  · rintro ⟨rfl, hp⟩
    refine ⟨A.pack [], _, ?_, (both _).mpr ⟨hp, rfl⟩, join.mpr ⟨r.valid, rfl⟩⟩
    rw [Model.app_nullary, Head.subst_id, A.unit]

end Spec
end KoreLean.Builtin.Collections.Meet
