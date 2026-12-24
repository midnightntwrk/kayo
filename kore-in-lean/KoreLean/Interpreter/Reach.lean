import KoreLean.Theory.Lower

/-! O(V * (V + E)) reverse-adjacency HashSet BFS reachability table replacing the
    O(E^4) per-vertex List saturation loop in `Facts.closure`. Proved membership-
    equivalent to `lower edges` with zero extra axioms. -/

namespace KoreLean.Exec.Reach

section
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α]

private def revStep (m : Std.HashMap α (List α)) (e : α × α) : Std.HashMap α (List α) :=
  m.insert e.2 (e.1 :: m.getD e.2 [])

private def revAdj (edges : List (α × α)) : Std.HashMap α (List α) :=
  edges.foldl revStep {}

private theorem mem_revAdj_aux (edges : List (α × α)) (m : Std.HashMap α (List α)) (a b : α) :
    a ∈ (edges.foldl revStep m).getD b [] ↔ (a, b) ∈ edges ∨ a ∈ m.getD b [] := by
  induction edges generalizing m with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨ea, eb⟩
    simp only [List.foldl_cons, ih, List.mem_cons]
    unfold revStep
    rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert]
    by_cases h : eb == b
    · have hb : eb = b := eq_of_beq h
      subst hb
      simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, List.mem_cons,
        Prod.mk.injEq, and_true]
      constructor
      · rintro (h1 | h2 | h3)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h2)
        · exact Or.inr h3
      · rintro ((rfl | h1) | h3)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h3)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.getD_eq_getD_getElem?]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      · rintro ((h0 | h1) | h2)
        · cases h0
          simp at h
        · exact Or.inl h1
        · exact Or.inr h2

private theorem mem_revAdj_iff (edges : List (α × α)) (a b : α) :
    a ∈ (revAdj edges).getD b [] ↔ (a, b) ∈ edges := by
  unfold revAdj
  rw [mem_revAdj_aux]
  simp

private def expandOne (xs : List α) (st : Std.HashSet α × List α × List α) :
    Std.HashSet α × List α × List α :=
  xs.foldl (fun (hs, acc, next) x =>
    if hs.contains x then (hs, acc, next)
    else (hs.insert x, x :: acc, x :: next)) st

private def expandFrontier (rev : Std.HashMap α (List α)) (frontier : List α)
    (hs : Std.HashSet α) (acc : List α) : Std.HashSet α × List α × List α :=
  frontier.foldl (fun st b => expandOne (rev.getD b []) st) (hs, acc, [])

private def bfsLoop (rev : Std.HashMap α (List α)) :
    Nat → Std.HashSet α → List α → List α → Std.HashSet α × List α × List α
  | _, hs, acc, [] => (hs, acc, [])
  | 0, hs, acc, frontier => (hs, acc, frontier)
  | n + 1, hs, acc, frontier =>
    let (hs', acc', next) := expandFrontier rev frontier hs acc
    bfsLoop rev n hs' acc' next

private structure Inv (edges : List (α × α)) (s : α)
    (hs : Std.HashSet α) (acc frontier : List α) : Prop where
  sync : ∀ x, hs.contains x = true ↔ x ∈ acc
  nodup : acc.Nodup
  root : s ∈ acc
  sound : ∀ x ∈ acc, Path (fun u v => (u, v) ∈ edges) x s
  fsub : ∀ x ∈ frontier, x ∈ acc
  closed : ∀ x y, (x, y) ∈ edges → y ∈ acc → y ∉ frontier → x ∈ acc

private theorem expandOne_preserves {edges : List (α × α)} {s b : α}
    {xs : List α} {hs : Std.HashSet α} {acc next : List α}
    (hb : b ∈ acc)
    (hxs : ∀ x ∈ xs, (x, b) ∈ edges)
    (hsync : ∀ x, hs.contains x = true ↔ x ∈ acc)
    (hnodup : acc.Nodup)
    (hroot : s ∈ acc)
    (hsound : ∀ x ∈ acc, Path (fun u v => (u, v) ∈ edges) x s)
    (hnsub : ∀ x ∈ next, x ∈ acc) :
    let r := expandOne xs (hs, acc, next)
    (∀ x, r.1.contains x = true ↔ x ∈ r.2.1) ∧
    r.2.1.Nodup ∧
    s ∈ r.2.1 ∧
    (∀ x ∈ r.2.1, Path (fun u v => (u, v) ∈ edges) x s) ∧
    (∀ x ∈ r.2.2, x ∈ r.2.1) ∧
    (∀ x ∈ acc, x ∈ r.2.1) ∧
    (∀ x ∈ next, x ∈ r.2.2) ∧
    (∀ x ∈ xs, x ∈ r.2.1) ∧
    (∀ x ∈ r.2.1, x ∈ acc ∨ x ∈ r.2.2) ∧
    (next ≠ [] ∨ r.2.2 = [] ∨ acc.length < r.2.1.length) := by
  induction xs generalizing hs acc next with
  | nil =>
    have h10 : next ≠ [] ∨ next = [] ∨ acc.length < acc.length := by
      cases next with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => exact Or.inl (by simp)
    refine ⟨hsync, hnodup, hroot, hsound, hnsub, fun _ h => h, fun _ h => h,
      fun _ h => False.elim (List.not_mem_nil h), fun _ h => Or.inl h, h10⟩
  | cons x xs ih =>
    unfold expandOne
    simp only [List.foldl_cons]
    by_cases hmem : hs.contains x = true
    · simp only [hmem, ↓reduceIte]
      have hxacc : x ∈ acc := (hsync x).mp hmem
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ :=
        ih hb (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hsync hnodup hroot hsound hnsub
      refine ⟨r1, r2, r3, r4, r5, r6, r7, ?_, r9, r10⟩
      intro y hy
      rcases List.mem_cons.mp hy with heq | hy'
      · subst heq; exact r6 y hxacc
      · exact r8 y hy'
    · have hfalse : hs.contains x = false := Bool.eq_false_iff.mpr hmem
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hxnot : x ∉ acc := fun h => hmem ((hsync x).mpr h)
      have hsync' : ∀ y, (hs.insert x).contains y = true ↔ y ∈ x :: acc := by
        intro y
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hsync, List.mem_cons]
        exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
      have hnodup' : (x :: acc).Nodup := List.nodup_cons.mpr ⟨hxnot, hnodup⟩
      have hsound' : ∀ y ∈ x :: acc, Path (fun u v => (u, v) ∈ edges) y s := by
        intro y hy
        rcases List.mem_cons.mp hy with heq | hy'
        · subst heq; exact .cons (hxs y (List.mem_cons_self ..)) (hsound b hb)
        · exact hsound y hy'
      have hnsub' : ∀ y ∈ x :: next, y ∈ x :: acc := by
        intro y hy
        rcases List.mem_cons.mp hy with heq | hy'
        · subst heq; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x (hnsub y hy')
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, _⟩ :=
        ih (List.mem_cons_of_mem x hb) (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          hsync' hnodup' (List.mem_cons_of_mem x hroot) hsound' hnsub'
      have hlen : acc.length < (expandOne xs (hs.insert x, x :: acc, x :: next)).2.1.length := by
        have hsub : x :: acc ⊆ (expandOne xs (hs.insert x, x :: acc, x :: next)).2.1 := r6
        have hle := hnodup'.length_le_of_subset hsub
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
      refine ⟨r1, r2, r3, r4, r5, fun y hy => r6 y (List.mem_cons_of_mem x hy),
        fun y hy => r7 y (List.mem_cons_of_mem x hy), ?_, ?_, Or.inr (Or.inr hlen)⟩
      · intro y hy
        rcases List.mem_cons.mp hy with heq | hy'
        · subst heq; exact r6 y (List.mem_cons_self ..)
        · exact r8 y hy'
      · intro y hy
        rcases r9 y hy with hy' | hyn
        · rcases List.mem_cons.mp hy' with heq | hya
          · subst heq; exact Or.inr (r7 y (List.mem_cons_self ..))
          · exact Or.inl hya
        · exact Or.inr hyn

private theorem expandFrontier_preserves {edges : List (α × α)} {s : α}
    {frontier : List α} {hs : Std.HashSet α} {acc : List α}
    (inv : Inv edges s hs acc frontier) :
    let r := expandFrontier (revAdj edges) frontier hs acc
    Inv edges s r.1 r.2.1 r.2.2 ∧ (r.2.2 = [] ∨ acc.length < r.2.1.length) := by
  have helper : ∀ (todo done : List α) (hs0 : Std.HashSet α) (acc0 next0 : List α),
      (∀ x, hs0.contains x = true ↔ x ∈ acc0) →
      acc0.Nodup →
      s ∈ acc0 →
      (∀ x ∈ acc0, Path (fun u v => (u, v) ∈ edges) x s) →
      (∀ x ∈ next0, x ∈ acc0) →
      (∀ x ∈ todo, x ∈ acc0) →
      (∀ x y, (x, y) ∈ edges → y ∈ done → x ∈ acc0) →
      (∀ x ∈ acc0, x ∈ acc ∨ x ∈ next0) →
      (∀ x ∈ acc, x ∈ acc0) →
      (next0 = [] ∨ acc.length < acc0.length) →
      let r := todo.foldl (fun st b => expandOne ((revAdj edges).getD b []) st) (hs0, acc0, next0)
      (∀ x, r.1.contains x = true ↔ x ∈ r.2.1) ∧
      r.2.1.Nodup ∧
      s ∈ r.2.1 ∧
      (∀ x ∈ r.2.1, Path (fun u v => (u, v) ∈ edges) x s) ∧
      (∀ x ∈ r.2.2, x ∈ r.2.1) ∧
      (∀ x y, (x, y) ∈ edges → y ∈ todo ++ done → x ∈ r.2.1) ∧
      (∀ x ∈ r.2.1, x ∈ acc ∨ x ∈ r.2.2) ∧
      (∀ x ∈ acc, x ∈ r.2.1) ∧
      (r.2.2 = [] ∨ acc.length < r.2.1.length) := by
    intro todo
    induction todo with
    | nil =>
      intro done hs0 acc0 next0 h1 h2 h3 h4 h5 _ h7 h8 h9 h10
      exact ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10⟩
    | cons b bs ih =>
      intro done hs0 acc0 next0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp only [List.foldl_cons]
      have hb : b ∈ acc0 := h6 b (List.mem_cons_self ..)
      have hxs : ∀ x ∈ (revAdj edges).getD b [], (x, b) ∈ edges :=
        fun x hx => (mem_revAdj_iff edges x b).mp hx
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
        expandOne_preserves hb hxs h1 h2 h3 h4 h5
      let st1 := expandOne ((revAdj edges).getD b []) (hs0, acc0, next0)
      have hdone' : ∀ x y, (x, y) ∈ edges → y ∈ b :: done → x ∈ st1.2.1 := by
        intro x y hxy hy
        rcases List.mem_cons.mp hy with heq | hyd
        · subst heq; exact e8 x ((mem_revAdj_iff edges x y).mpr hxy)
        · exact e6 x (h7 x y hxy hyd)
      have hor' : ∀ x ∈ st1.2.1, x ∈ acc ∨ x ∈ st1.2.2 := by
        intro x hx
        rcases e9 x hx with h0 | h1n
        · rcases h8 x h0 with ha | hn0
          · exact Or.inl ha
          · exact Or.inr (e7 x hn0)
        · exact Or.inr h1n
      have hgrow' : st1.2.2 = [] ∨ acc.length < st1.2.1.length := by
        rcases h10 with hne0 | hlt0
        · rcases e10 with hbad | hnil | hinc
          · exact False.elim (hbad hne0)
          · exact Or.inl hnil
          · have hacc_le : acc.length ≤ acc0.length := inv.nodup.length_le_of_subset h9
            exact Or.inr (Nat.lt_of_le_of_lt hacc_le hinc)
        · have hle : acc0.length ≤ st1.2.1.length := h2.length_le_of_subset e6
          exact Or.inr (Nat.lt_of_lt_of_le hlt0 hle)
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
        ih (b :: done) st1.1 st1.2.1 st1.2.2 e1 e2 e3 e4 e5
          (fun x hx => e6 x (h6 x (List.mem_cons_of_mem b hx)))
          hdone' hor' (fun x hx => e6 x (h9 x hx)) hgrow'
      refine ⟨r1, r2, r3, r4, r5, ?_, r7, r8, r9⟩
      intro x y hxy hy
      apply r6 x y hxy
      rcases List.mem_append.mp hy with hbb | hd
      · rcases List.mem_cons.mp hbb with rfl | hbs
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact List.mem_append_left _ hbs
      · exact List.mem_append_right _ (List.mem_cons_of_mem b hd)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
    helper frontier [] hs acc [] inv.sync inv.nodup inv.root inv.sound
      (fun _ h => False.elim (List.not_mem_nil h))
      inv.fsub (fun _ _ _ h => False.elim (List.not_mem_nil h))
      (fun _ h => Or.inl h) (fun _ h => h) (Or.inl rfl)
  refine ⟨⟨r1, r2, r3, r4, r5, ?_⟩, r9⟩
  intro x y hxy hy hnotnext
  rcases r7 y hy with hyacc | hynext
  · by_cases hyf : y ∈ frontier
    · exact r6 x y hxy (List.mem_append_left _ hyf)
    · exact r8 x (inv.closed x y hxy hyacc hyf)
  · exact False.elim (hnotnext hynext)

omit [LawfulBEq α] in
private theorem inv_bound {edges : List (α × α)} {s : α}
    {hs : Std.HashSet α} {acc frontier : List α}
    (inv : Inv edges s hs acc frontier) : acc.length ≤ edges.length + 1 := by
  have sub : acc ⊆ s :: edges.map Prod.fst := by
    intro a ha
    cases inv.sound a ha with
    | refl => exact List.mem_cons_self ..
    | cons edge _ => exact List.mem_cons_of_mem s (List.mem_map.mpr ⟨_, edge, rfl⟩)
  simpa only [List.length_cons, List.length_map] using inv.nodup.length_le_of_subset sub

private theorem bfsLoop_done {edges : List (α × α)} {s : α} :
    ∀ (fuel : Nat) (hs : Std.HashSet α) (acc frontier : List α),
      Inv edges s hs acc frontier →
      edges.length + 2 ≤ acc.length + fuel →
      let r := bfsLoop (revAdj edges) fuel hs acc frontier
      Inv edges s r.1 r.2.1 [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro hs acc frontier inv hbound
    have hle := inv_bound inv
    omega
  | succ n ih =>
    intro hs acc frontier inv hbound
    cases frontier with
    | nil => exact inv
    | cons b bs =>
      unfold bfsLoop
      obtain ⟨inv', hstep⟩ := expandFrontier_preserves inv
      cases heq : expandFrontier (revAdj edges) (b :: bs) hs acc with
      | mk hs' rest =>
        cases rest with
        | mk acc' next =>
          rw [heq] at inv' hstep
          dsimp only at inv' hstep ⊢
          rcases hstep with rfl | hlt
          · cases n <;> exact inv'
          · exact ih hs' acc' next inv' (by omega)

/-- Exact BFS reachability from `s` along reversed edges. -/
private def bfs (rev : Std.HashMap α (List α)) (edges : List (α × α)) (s : α) :
    Std.HashSet α × List α :=
  let initSet : Std.HashSet α := ({} : Std.HashSet α).insert s
  let r := bfsLoop rev (edges.length + 2) initSet [s] [s]
  (r.1, r.2.1)

private theorem bfs_inv (edges : List (α × α)) (s : α) :
    let r := bfs (revAdj edges) edges s
    Inv edges s r.1 r.2 [] := by
  have initInv : Inv edges s (({} : Std.HashSet α).insert s) [s] [s] := {
    sync := by
      intro x
      rw [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false,
        beq_iff_eq, List.mem_singleton]
      exact ⟨Eq.symm, Eq.symm⟩
    nodup := by simp
    root := List.mem_singleton.mpr rfl
    sound := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact .refl _
    fsub := fun _ h => h
    closed := by
      intro _ y _ hy hnot
      exact False.elim (hnot hy)
  }
  have hlen : edges.length + 2 ≤ ([s] : List α).length + (edges.length + 2) := by
    simp
  exact bfsLoop_done (edges.length + 2) _ [s] [s] initInv hlen

omit [BEq α] [Hashable α] [LawfulBEq α] in
private theorem path_mem_of_closed {edges : List (α × α)} {acc : List α} {a b : α}
    (closed : ∀ x y, (x, y) ∈ edges → y ∈ acc → x ∈ acc)
    (p : Path (fun u v => (u, v) ∈ edges) a b) (hb : b ∈ acc) : a ∈ acc := by
  induction p with
  | refl => exact hb
  | cons e _ ih => exact closed _ _ e (ih hb)

theorem mem_bfs_iff (edges : List (α × α)) (s x : α) :
    x ∈ (bfs (revAdj edges) edges s).2 ↔ Path (fun u v => (u, v) ∈ edges) x s := by
  have inv := bfs_inv edges s
  constructor
  · exact inv.sound x
  · intro p
    exact path_mem_of_closed (fun u v huv hv => inv.closed u v huv hv (List.not_mem_nil)) p inv.root

theorem contains_bfs_iff (edges : List (α × α)) (s x : α) :
    (bfs (revAdj edges) edges s).1.contains x = true ↔ Path (fun u v => (u, v) ∈ edges) x s := by
  have inv := bfs_inv edges s
  rw [inv.sync, mem_bfs_iff]

/-- Precomputed reachability table over `edges` with O(1) HashSet membership
    and O(V * (V + E)) build time. -/
structure ReachTable (edges : List (α × α)) where
  lists : Std.HashMap α (List α)
  sets : Std.HashMap α (Std.HashSet α)
  list_mem : ∀ s x, x ∈ (lists[s]?).getD [s] ↔ Path (fun u v => (u, v) ∈ edges) x s
  set_mem : ∀ s x, (match sets[s]? with | some hs => hs.contains x | none => x == s) = true ↔
    Path (fun u v => (u, v) ∈ edges) x s

namespace ReachTable

def list {edges : List (α × α)} (t : ReachTable edges) (s : α) : List α :=
  (t.lists[s]?).getD [s]

def contains {edges : List (α × α)} (t : ReachTable edges) (s x : α) : Bool :=
  match t.sets[s]? with
  | some hs => hs.contains x
  | none => x == s

theorem mem_list_iff {edges : List (α × α)} (t : ReachTable edges) (s x : α) :
    x ∈ t.list s ↔ x ∈ lower edges s := by
  rw [list, t.list_mem, Exec.Context.mem_lower_iff]

theorem contains_eq_lower {edges : List (α × α)} (t : ReachTable edges) (s x : α) :
    t.contains s x = (lower edges s).contains x := by
  apply Bool.eq_iff_iff.mpr
  rw [contains, t.set_mem, List.contains_iff_mem, Exec.Context.mem_lower_iff]

omit [BEq α] [Hashable α] [LawfulBEq α] in
private theorem unindexed_path_eq {edges : List (α × α)} {s x : α}
    (hnot : ∀ e ∈ edges, e.2 ≠ s) :
    Path (fun u v => (u, v) ∈ edges) x s ↔ x = s := by
  constructor
  · intro p
    cases p with
    | refl => rfl
    | cons e rest =>
      have lastEdge : ∀ {a b : α}, Path (fun u v => (u, v) ∈ edges) a b →
          a = b ∨ ∃ w, (w, b) ∈ edges := by
        intro a b q
        induction q with
        | refl => exact Or.inl rfl
        | cons e' _ ih =>
          rcases ih with rfl | ⟨w, hw⟩
          · exact Or.inr ⟨_, e'⟩
          · exact Or.inr ⟨w, hw⟩
      rcases lastEdge rest with rfl | ⟨w, hw⟩
      · exact False.elim (hnot _ e rfl)
      · exact False.elim (hnot _ hw rfl)
  · rintro rfl; exact .refl _

def build (edges : List (α × α)) : ReachTable edges :=
  let rev := revAdj edges
  let targets := (edges.map Prod.snd).eraseDups
  let step : Std.HashMap α (List α) × Std.HashMap α (Std.HashSet α) → α →
      Std.HashMap α (List α) × Std.HashMap α (Std.HashSet α) :=
    fun (lm, sm) s =>
      let (hs, ls) := bfs rev edges s
      (lm.insert s ls, sm.insert s hs)
  let pair := targets.foldl step ({}, {})
  have hmaps : ∀ (ts : List α) (l0 : Std.HashMap α (List α)) (s0 : Std.HashMap α (Std.HashSet α)),
      let r := ts.foldl step (l0, s0)
      (∀ s, s ∈ ts → r.1[s]? = some (bfs rev edges s).2 ∧ r.2[s]? = some (bfs rev edges s).1) ∧
      (∀ s, s ∉ ts → r.1[s]? = l0[s]? ∧ r.2[s]? = s0[s]?) := by
    intro ts
    induction ts with
    | nil => intro l0 s0; exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ => ⟨rfl, rfl⟩⟩
    | cons t ts ih =>
      intro l0 s0
      simp only [List.foldl_cons]
      obtain ⟨hIn, hOut⟩ := ih (l0.insert t (bfs rev edges t).2) (s0.insert t (bfs rev edges t).1)
      constructor
      · intro s hs
        rcases List.mem_cons.mp hs with heq | hmem
        · subst heq
          by_cases hts : s ∈ ts
          · exact hIn s hts
          · obtain ⟨hl, hsr⟩ := hOut s hts
            rw [hl, hsr, Std.HashMap.getElem?_insert_self, Std.HashMap.getElem?_insert_self]
            exact ⟨rfl, rfl⟩
        · exact hIn s hmem
      · intro s hnot
        have hne : t ≠ s := fun h => hnot (h ▸ List.mem_cons_self ..)
        have hnot' : s ∉ ts := fun h => hnot (List.mem_cons_of_mem t h)
        obtain ⟨hl, hsr⟩ := hOut s hnot'
        have hbeq : (t == s) = false := beq_false_of_ne hne
        rw [hl, hsr, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, hbeq]
        exact ⟨rfl, rfl⟩
  have ⟨hIn, hOut⟩ := hmaps targets {} {}
  { lists := pair.1
    sets := pair.2
    list_mem := by
      intro s x
      by_cases hs : s ∈ targets
      · rw [(hIn s hs).1, Option.getD_some, mem_bfs_iff]
      · rw [(hOut s hs).1, Std.HashMap.getElem?_empty, Option.getD_none, List.mem_singleton]
        have hnot : ∀ e ∈ edges, e.2 ≠ s := by
          intro e he heq
          apply hs
          rw [List.mem_eraseDups]
          exact List.mem_map.mpr ⟨e, he, heq⟩
        exact (unindexed_path_eq hnot).symm
    set_mem := by
      intro s x
      by_cases hs : s ∈ targets
      · rw [(hIn s hs).2]
        exact contains_bfs_iff edges s x
      · rw [(hOut s hs).2, Std.HashMap.getElem?_empty]
        simp only [beq_iff_eq]
        have hnot : ∀ e ∈ edges, e.2 ≠ s := by
          intro e he heq
          apply hs
          rw [List.mem_eraseDups]
          exact List.mem_map.mpr ⟨e, he, heq⟩
        exact (unindexed_path_eq hnot).symm }

end ReachTable

end
end KoreLean.Exec.Reach
