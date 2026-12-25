import RegexSpec.Regex
import RegexSpec.RegexEqns
import RegexProofs.Denotes

open KayoSpec KayoSpec.RegexSpec
namespace RegexProofs

@[simp] theorem kres_pure {α : Type} (a : α) : (pure a : KayoRes α) = .ok a := rfl
@[simp] theorem kres_bind_ok {α β : Type} (a : α) (f : α → KayoRes β) :
    (KayoRes.ok a >>= f) = f a := rfl
@[simp] theorem kres_lift {α : Type} (r : KayoRes α) : (KayoLift.kLift r : KayoRes α) = r := rfl

def CmpSound (α : Type) [KayoCmp α] : Prop := ∀ a b : α, KayoCmp.kCmp a b = .eq → a = b

theorem ord_then {o o2 : Ordering} (h : (match o with | .eq => o2 | o => o) = .eq) :
    o = .eq ∧ o2 = .eq := by
  cases o <;> simp_all

theorem cmpSound_u8 : CmpSound UInt8 := by
  intro a b h
  have h : compare a b = .eq := h
  simp only [compare, compareOfLessAndEq] at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem cmpSound_u64 : CmpSound UInt64 := by
  intro a b h
  have h : compare a b = .eq := h
  simp only [compare, compareOfLessAndEq] at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem cmpSound_bool : CmpSound Bool := by
  intro a b
  cases a <;> cases b <;> decide

theorem cmpSound_prod {α β : Type} [KayoCmp α] [KayoCmp β] (ha : CmpSound α) (hb : CmpSound β) :
    CmpSound (α × β) := by
  intro a b h
  obtain ⟨h1, h2⟩ := ord_then h
  exact Prod.ext (ha _ _ h1) (hb _ _ h2)

theorem cmpSound_list {α : Type} [KayoCmp α] (ha : CmpSound α) : CmpSound (List α) := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons => cases h
  | cons x xs ih => intro b h; cases b with
    | nil => cases h
    | cons y ys =>
      obtain ⟨h1, h2⟩ := ord_then h
      rw [ha _ _ h1, ih _ h2]

theorem cmpSound_option {α : Type} [KayoCmp α] (ha : CmpSound α) : CmpSound (Option α) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · exact congrArg some (ha _ _ h)

theorem cmp_re_eq (x y : Re) (h : __kayo_cmp_Re x y = .eq) : x = y := by
  induction x generalizing y with
  | Seq a b iha ihb | Alt a b iha ihb =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    obtain ⟨h1, h2⟩ := ord_then h
    rw [iha _ h1, ihb _ h2]
  | Star a iha | Plus a iha =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    rw [iha _ h]
  | Rep a lo hi iha =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    obtain ⟨h1, h2⟩ := ord_then h
    obtain ⟨h2, h3⟩ := ord_then h2
    rw [iha _ h1, cmpSound_u64 _ _ h2, cmpSound_option cmpSound_u64 _ _ h3]
  | Empty | Eps | Utf8Mb | StartAnchor | EndAnchor =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> first | rfl | (simp [__kayo_tag_Re] at h; done)
  | Byte c =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    rw [cmpSound_u8 _ _ h]
  | Class neg rs =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    obtain ⟨h1, h2⟩ := ord_then h
    rw [cmpSound_bool _ _ h1, cmpSound_list (cmpSound_prod cmpSound_u8 cmpSound_u8) _ _ h2]
  | Utf8MbExcept excl =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    rw [cmpSound_list (cmpSound_list cmpSound_u8) _ _ h]
  | Utf8Ws ws | WordBoundary ws =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    rw [cmpSound_bool _ _ h]
  | Utf8Tail lo hi more =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    obtain ⟨h1, h2⟩ := ord_then h
    obtain ⟨h2, h3⟩ := ord_then h2
    rw [cmpSound_u8 _ _ h1, cmpSound_u8 _ _ h2, cmpSound_u8 _ _ h3]
  | Utf8TailExcept lo hi more excl =>
    cases y <;> simp only [__kayo_cmp_Re] at h <;> try (simp [__kayo_tag_Re] at h; done)
    obtain ⟨h1, h2⟩ := ord_then h
    obtain ⟨h2, h3⟩ := ord_then h2
    obtain ⟨h3, h4⟩ := ord_then h3
    rw [cmpSound_u8 _ _ h1, cmpSound_u8 _ _ h2, cmpSound_u8 _ _ h3,
      cmpSound_list (cmpSound_list cmpSound_u8) _ _ h4]

theorem re_beq_eq {x y : Re} (h : (x == y) = true) : x = y :=
  cmp_re_eq x y (by simpa [BEq.beq] using h)

theorem word_byte_eq (b : UInt8) : __kayo_fn_re_is_word_byte b = isWordByte b := by
  revert b
  decide

theorem boundary_ok_eq (p pna nna pw nw : Bool) :
    __kayo_fn_re_boundary_ok p pna nna pw nw = (!(pna || nna) && ((pw != nw) == p)) := by
  cases p <;> cases pna <;> cases nna <;> cases pw <;> cases nw <;> rfl

theorem in_ranges_eq (b : UInt8) (rs : List (UInt8 × UInt8)) :
    __kayo_fn_re_byte_in_ranges b rs = .ok (byteInRanges b rs) := by
  induction rs with
  | nil => simp [__kayo_fn_re_byte_in_ranges, byteInRanges]
  | cons h t ih =>
    obtain ⟨lo, hi⟩ := h
    by_cases h1 : lo ≤ b <;> by_cases h2 : b ≤ hi <;>
      simp [__kayo_fn_re_byte_in_ranges, ih, byteInRanges, h1, h2]

theorem class_match_eq (neg : Bool) (rs : List (UInt8 × UInt8)) (b : UInt8) :
    __kayo_fn_re_class_match neg rs b = .ok (classMatch neg rs b) := by
  cases neg <;> simp [__kayo_fn_re_class_match, in_ranges_eq, classMatch]

theorem contains_spec (rs : List Re) (x : Re) :
    ∃ v, __kayo_fn_re_list_contains rs x = .ok v ∧ (v = true → x ∈ rs) := by
  induction rs with
  | nil => simp [__kayo_fn_re_list_contains]
  | cons h t ih =>
    obtain ⟨v, hv, hm⟩ := ih
    by_cases hx : (h == x) = true
    · exact ⟨true, by simp [__kayo_fn_re_list_contains, hx], fun _ => by simp [re_beq_eq hx]⟩
    · exact ⟨v, by simp [__kayo_fn_re_list_contains, hx, hv], fun h => by simp [hm h]⟩

theorem union_spec (acc xs : List Re) :
    ∃ out, __kayo_fn_re_union acc xs = .ok out ∧ (∀ y, y ∈ out → y ∈ acc ∨ y ∈ xs) ∧
      (∀ y, y ∈ acc → y ∈ out) ∧ (∀ y, y ∈ xs → y = .Empty ∨ y ∈ out) := by
  induction xs generalizing acc with
  | nil => exact ⟨acc, by simp [__kayo_fn_re_union], by simp, by simp, by simp⟩
  | cons h rest ih =>
    by_cases he : (h == Re.Empty) = true
    · obtain ⟨out, ho, h1, h2, h3⟩ := ih acc
      refine ⟨out, by simp [__kayo_fn_re_union, he, ho], ?_, h2, ?_⟩
      · intro y hy
        rcases h1 y hy with h | h <;> simp [h]
      · intro y hy
        rcases List.mem_cons.1 hy with h | h
        · exact .inl (h ▸ re_beq_eq he)
        · exact h3 y h
    · obtain ⟨c, hc, hcm⟩ := contains_spec acc h
      cases c with
      | true =>
        obtain ⟨out, ho, h1, h2, h3⟩ := ih acc
        refine ⟨out, by simp [__kayo_fn_re_union, he, hc, ho], ?_, h2, ?_⟩
        · intro y hy
          rcases h1 y hy with h | h <;> simp [h]
        · intro y hy
          rcases List.mem_cons.1 hy with h | h
          · exact .inr (h ▸ h2 _ (hcm rfl))
          · exact h3 y h
      | false =>
        obtain ⟨out, ho, h1, h2, h3⟩ := ih (acc ++ [h])
        refine ⟨out, by simp [__kayo_fn_re_union, he, hc, ho], ?_, ?_, ?_⟩
        · intro y hy
          rcases h1 y hy with h | h
          · rcases List.mem_append.1 h with h | h
            · exact .inl h
            · exact .inr (by simp_all)
          · exact .inr (by simp [h])
        · intro y hy
          exact h2 y (by simp [hy])
        · intro y hy
          rcases List.mem_cons.1 hy with h | h
          · exact .inr (h2 y (by simp [h]))
          · exact h3 y h

theorem seq_list_spec (rs : List Re) (tail : Re) :
    ∃ out, __kayo_fn_re_seq_list rs tail = .ok out ∧
      (∀ y, y ∈ out → ∃ h, h ∈ rs ∧ y = __kayo_fn_re_mk_seq h tail) ∧
      (∀ h, h ∈ rs → __kayo_fn_re_mk_seq h tail = .Empty ∨ __kayo_fn_re_mk_seq h tail ∈ out) := by
  induction rs with
  | nil => exact ⟨[], by simp [__kayo_fn_re_seq_list], by simp, by simp⟩
  | cons h rest ih =>
    obtain ⟨tl, ht, h1, h2⟩ := ih
    by_cases he : (__kayo_fn_re_mk_seq h tail == Re.Empty) = true
    · refine ⟨tl, by simp [__kayo_fn_re_seq_list, ht, he], ?_, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := h1 y hy
        exact ⟨x, by simp [hx], rfl⟩
      · intro x hx
        rcases List.mem_cons.1 hx with h | h
        · exact .inl (h ▸ re_beq_eq he)
        · exact h2 x h
    · obtain ⟨c, hc, hcm⟩ := contains_spec tl (__kayo_fn_re_mk_seq h tail)
      cases c with
      | true =>
        refine ⟨tl, by simp [__kayo_fn_re_seq_list, ht, he, hc], ?_, ?_⟩
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := h1 y hy
          exact ⟨x, by simp [hx], rfl⟩
        · intro x hx
          rcases List.mem_cons.1 hx with h | h
          · exact .inr (h ▸ hcm rfl)
          · exact h2 x h
      | false =>
        refine ⟨__kayo_fn_re_mk_seq h tail :: tl, by simp [__kayo_fn_re_seq_list, ht, he, hc], ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.1 hy with hy | hy
          · exact ⟨h, by simp, hy⟩
          · obtain ⟨x, hx, rfl⟩ := h1 y hy
            exact ⟨x, by simp [hx], rfl⟩
        · intro x hx
          rcases List.mem_cons.1 hx with h | h
          · exact .inr (by simp [h])
          · rcases h2 x h with h | h
            · exact .inl h
            · exact .inr (by simp [h])

theorem filter_spec (xs : List (List UInt8)) (b : UInt8) :
    ∃ out, __kayo_fn_re_filter_byte_prefix xs b = .ok out ∧ (∀ t, t ∈ out ↔ (b :: t) ∈ xs) ∧
      out.length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨[], by simp [__kayo_fn_re_filter_byte_prefix], by simp, by simp⟩
  | cons x rest ih =>
    obtain ⟨tl, ht, h1, h2⟩ := ih
    cases x with
    | nil => exact ⟨tl, by simp [__kayo_fn_re_filter_byte_prefix, ht], by simp [h1], by simp; omega⟩
    | cons h tail =>
      by_cases hb : h = b
      · refine ⟨tail :: tl, by simp [__kayo_fn_re_filter_byte_prefix, ht, hb], ?_, by simp [h2]⟩
        intro t
        simp [h1, hb]
      · refine ⟨tl, by simp [__kayo_fn_re_filter_byte_prefix, ht, hb], ?_, by simp; omega⟩
        intro t
        simp [h1, Ne.symm hb]

theorem iter_nil_inv {P : List UInt8 → List UInt8 → List UInt8 → Prop} {n : Nat}
    {pre w post : List UInt8} (h : Iter P n pre w post) (hw : w = []) : n = 0 ∨ P pre [] post := by
  cases h with
  | zero => exact .inl rfl
  | succ h1 _ =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hw
    exact .inr (by simpa using h1)

theorem iter_pad {P : List UInt8 → List UInt8 → List UInt8 → Prop} {n : Nat}
    {pre w post : List UInt8} (hp : P pre [] (w ++ post)) (h : Iter P n pre w post) (k : Nat) :
    Iter P (n + k) pre w post := by
  induction k with
  | zero => exact h
  | succ k ih => exact Iter.succ (w1 := []) hp (by simpa using ih)

theorem iter_null {P : List UInt8 → List UInt8 → List UInt8 → Prop} {pre post : List UInt8}
    (hp : P pre [] post) (n : Nat) : Iter P n pre [] post := by
  simpa using iter_pad (w := []) hp (.zero pre post) n

theorem iter_cons_inv {P : List UInt8 → List UInt8 → List UInt8 → Prop} {n : Nat}
    {pre v post : List UInt8} (h : Iter P n pre v post) {b : UInt8} {w : List UInt8}
    (hv : v = b :: w) :
    ∃ e j w1 w2, n = e + 1 + j ∧ (e ≠ 0 → P pre [] (b :: w ++ post)) ∧ w = w1 ++ w2 ∧
      P pre (b :: w1) (w2 ++ post) ∧ Iter P j (pre ++ b :: w1) w2 post := by
  induction h with
  | zero => cases hv
  | @succ n pre w1 w2 post h1 h2 ih =>
    cases w1 with
    | nil =>
      simp only [List.nil_append] at hv
      obtain ⟨e, j, u1, u2, hn, he, hw, hp, hi⟩ := ih hv
      refine ⟨e + 1, j, u1, u2, by omega, fun _ => ?_, hw, by simpa using hp, by simpa using hi⟩
      subst hv
      exact h1
    | cons x w1 =>
      simp only [List.cons_append, List.cons.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨0, n, w1, w2, by omega, fun h => absurd rfl h, rfl, h1, h2⟩

theorem iter_append {P : List UInt8 → List UInt8 → List UInt8 → Prop} {m n : Nat}
    {pre w1 q : List UInt8} (h1 : Iter P m pre w1 q) {w2 post : List UInt8} (hq : q = w2 ++ post)
    (h2 : Iter P n (pre ++ w1) w2 post) : Iter P (m + n) pre (w1 ++ w2) post := by
  induction h1 generalizing n w2 post with
  | zero => simpa using h2
  | @succ k pre u1 u2 q hp _ ih =>
    subst hq
    have := ih rfl (by simpa using h2)
    have := Iter.succ (w1 := u1) (by simpa using hp) this
    simpa [Nat.add_right_comm] using this

theorem iter_flatten {P Q : List UInt8 → List UInt8 → List UInt8 → Prop}
    (hpq : ∀ pre w post, P pre w post → ∃ n, Iter Q n pre w post) {m : Nat}
    {pre w post : List UInt8} (h : Iter P m pre w post) : ∃ n, Iter Q n pre w post := by
  induction h with
  | zero => exact ⟨0, .zero _ _⟩
  | succ hp _ ih =>
    obtain ⟨n1, h1⟩ := hpq _ _ _ hp
    obtain ⟨n2, h2⟩ := ih
    exact ⟨n1 + n2, iter_append h1 rfl h2⟩

theorem iter_mono {P Q : List UInt8 → List UInt8 → List UInt8 → Prop}
    (hpq : ∀ pre w post, P pre w post → Q pre w post) {m : Nat}
    {pre w post : List UInt8} (h : Iter P m pre w post) : Iter Q m pre w post := by
  induction h with
  | zero => exact .zero _ _
  | succ hp _ ih => exact .succ (hpq _ _ _ hp) ih

theorem iter_one {P : List UInt8 → List UInt8 → List UInt8 → Prop} {pre w post : List UInt8}
    (h : P pre w post) : Iter P 1 pre w post := by
  simpa using Iter.succ (w1 := w) (w2 := []) (post := post) (by simpa using h) (.zero _ _)

theorem den_seq_nil (a b : Re) (pre post : List UInt8) :
    Denotes (.Seq a b) pre [] post ↔ Denotes a pre [] post ∧ Denotes b pre [] post := by
  constructor
  · rintro ⟨w1, w2, h, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨[], [], rfl, by simpa using h1, by simpa using h2⟩

theorem den_seq_eps_left (b : Re) (pre w post : List UInt8) :
    Denotes (.Seq .Eps b) pre w post ↔ Denotes b pre w post := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    cases (h1 : w1 = [])
    simpa using h2
  · intro h
    exact ⟨[], w, rfl, rfl, by simpa using h⟩

theorem den_seq_eps_right (a : Re) (pre w post : List UInt8) :
    Denotes (.Seq a .Eps) pre w post ↔ Denotes a pre w post := by
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    cases (h2 : w2 = [])
    simpa using h1
  · intro h
    exact ⟨w, [], by simp, by simpa using h, rfl⟩

theorem den_mk_seq (a b : Re) (pre w post : List UInt8) :
    Denotes (__kayo_fn_re_mk_seq a b) pre w post ↔ Denotes (.Seq a b) pre w post := by
  by_cases ha : a = .Empty
  · subst ha
    simp [__kayo_fn_re_mk_seq, Denotes]
  by_cases ha' : a = .Eps
  · subst ha'
    simp [__kayo_fn_re_mk_seq, den_seq_eps_left]
  by_cases hb : b = .Empty
  · subst hb
    cases a <;> simp_all [__kayo_fn_re_mk_seq, Denotes]
  by_cases hb' : b = .Eps
  · subst hb'
    cases a <;> simp_all [__kayo_fn_re_mk_seq, den_seq_eps_right]
  cases a <;> cases b <;> simp_all [__kayo_fn_re_mk_seq]

theorem wf_mk_seq (a b : Re) (ha : WellFormed a) (hb : WellFormed b) :
    WellFormed (__kayo_fn_re_mk_seq a b) := by
  cases a <;> cases b <;> simp_all [__kayo_fn_re_mk_seq, WellFormed]

theorem den_star_one (a : Re) (pre w post : List UInt8) (h : Denotes a pre w post) :
    Denotes (.Star a) pre w post := ⟨1, iter_one h⟩

theorem den_mk_star (a : Re) (pre w post : List UInt8) :
    Denotes (__kayo_fn_re_mk_star a) pre w post ↔ Denotes (.Star a) pre w post := by
  cases a with
  | Empty =>
    constructor
    · intro h
      cases (h : w = [])
      exact ⟨0, .zero _ _⟩
    · rintro ⟨n, h⟩
      cases h with
      | zero => rfl
      | succ h1 _ => exact absurd h1 id
  | Eps =>
    constructor
    · intro h
      cases (h : w = [])
      exact ⟨0, .zero _ _⟩
    · rintro ⟨n, h⟩
      show w = []
      induction h with
      | zero => rfl
      | succ h1 _ ih =>
        cases (h1 : _ = [])
        simpa using ih
  | Star x =>
    constructor
    · intro h
      exact den_star_one _ _ _ _ h
    · rintro ⟨n, h⟩
      exact iter_flatten (fun _ _ _ h => h) h
  | Plus x =>
    constructor
    · rintro ⟨n, h⟩
      exact ⟨n, iter_mono (fun _ _ _ h => ⟨0, iter_one h⟩) h⟩
    · rintro ⟨n, h⟩
      exact iter_flatten (fun _ _ _ ⟨k, h⟩ => ⟨k + 1, h⟩) h
  | _ => exact Iff.rfl

theorem wf_mk_star (a : Re) (ha : WellFormed a) : WellFormed (__kayo_fn_re_mk_star a) := by
  cases a <;> simp_all [__kayo_fn_re_mk_star, WellFormed, Id.run, pure]

theorem nullable_spec (r : Re) (hwf : WellFormed r) (pre post : List UInt8) :
    ∃ v, __kayo_fn_re_nullable_at r pre.isEmpty post.isEmpty (prevNonAscii pre) (nextNonAscii post)
        (prevWord pre) (nextWord post) = .ok v ∧ (v = true ↔ Denotes r pre [] post) := by
  induction r with
  | Empty | Byte _ | Class _ _ | Utf8Mb | Utf8MbExcept _ | Utf8Tail _ _ _ | Utf8TailExcept _ _ _ _ =>
    exact ⟨false, by simp [__kayo_fn_re_nullable_at],
      by simp [Denotes, isUtf8Mb, utf8TailMatch]⟩
  | Utf8Ws ws =>
    exact ⟨false, by simp [__kayo_fn_re_nullable_at],
      by cases ws <;> simp [Denotes, isUtf8Mb, utf8WhiteSpace]⟩
  | Eps => exact ⟨true, by simp [__kayo_fn_re_nullable_at], by simp [Denotes]⟩
  | Star a _ => exact ⟨true, by simp [__kayo_fn_re_nullable_at], by simpa using ⟨0, .zero _ _⟩⟩
  | StartAnchor => exact ⟨_, by simp [__kayo_fn_re_nullable_at]; rfl, by simp [Denotes]⟩
  | EndAnchor => exact ⟨_, by simp [__kayo_fn_re_nullable_at]; rfl, by simp [Denotes]⟩
  | WordBoundary p =>
    exact ⟨_, by simp [__kayo_fn_re_nullable_at]; rfl,
      by simp [Denotes, boundary_ok_eq, wordBoundary]⟩
  | Seq a b iha ihb =>
    obtain ⟨va, ha, hva⟩ := iha hwf.1
    obtain ⟨vb, hb, hvb⟩ := ihb hwf.2
    refine ⟨va && vb, by cases va <;> simp [__kayo_fn_re_nullable_at, ha, hb], ?_⟩
    rw [den_seq_nil, ← hva, ← hvb]
    simp
  | Alt a b iha ihb =>
    obtain ⟨va, ha, hva⟩ := iha hwf.1
    obtain ⟨vb, hb, hvb⟩ := ihb hwf.2
    refine ⟨va || vb, by cases va <;> simp [__kayo_fn_re_nullable_at, ha, hb], ?_⟩
    simp only [Denotes]
    rw [← hva, ← hvb]
    simp
  | Plus a iha =>
    obtain ⟨va, ha, hva⟩ := iha hwf
    refine ⟨va, by simp [__kayo_fn_re_nullable_at, ha], ?_⟩
    rw [hva]
    constructor
    · intro h
      exact ⟨0, iter_null h 1⟩
    · rintro ⟨n, h⟩
      rcases iter_nil_inv h rfl with h | h
      · omega
      · exact h
  | Rep a lo hi iha =>
    obtain ⟨va, ha, hva⟩ := iha hwf.1
    by_cases hlo : lo = 0
    · subst hlo
      exact ⟨true, by simp [__kayo_fn_re_nullable_at], by
        simpa using ⟨0, by simp, by simp, .zero _ _⟩⟩
    · refine ⟨va, by simp [__kayo_fn_re_nullable_at, ha, hlo], ?_⟩
      rw [hva]
      constructor
      · intro h
        refine ⟨lo.toNat, Nat.le_refl _, fun m hm => ?_, iter_null h _⟩
        exact UInt64.le_iff_toNat_le.1 (hwf.2 m hm)
      · rintro ⟨n, hn, _, h⟩
        rcases iter_nil_inv h rfl with h | h
        · subst h
          exact absurd (UInt64.toNat_inj.1 (by simpa using hn)) hlo
        · exact h

@[simp] theorem and_ite (p q : Prop) [Decidable p] [Decidable q] :
    (if decide p = true then KayoRes.ok (decide q) else KayoRes.ok false) =
      KayoRes.ok (decide (p ∧ q)) := by
  by_cases p <;> simp [*]

@[simp] theorem or_ite (p q : Prop) [Decidable p] [Decidable q] :
    (if decide p = true then KayoRes.ok true else KayoRes.ok (decide q)) =
      KayoRes.ok (decide (p ∨ q)) := by
  by_cases p <;> simp [*]

theorem and_ite' (p q : Prop) [Decidable p] [Decidable q] :
    (if p then KayoRes.ok (decide q) else KayoRes.ok false) = KayoRes.ok (decide (p ∧ q)) := by
  by_cases p <;> simp [*]

theorem ksub_one_u8 (m : UInt8) (h : m ≠ 0) :
    KayoInt.kSub m 1 = .ok (m - 1) ∧ (m - 1).toNat + 1 = m.toNat := by
  have h0 : m.toNat ≠ 0 := fun h' => h (UInt8.toNat_inj.1 h')
  have h1 : (m - 1).toNat = m.toNat - 1 :=
    UInt8.toNat_sub_of_le m 1 (UInt8.le_iff_toNat_le.2 (by simp; omega))
  refine ⟨?_, by omega⟩
  simp only [KayoInt.kSub]
  split
  · rename_i hlt
    simp at hlt
    omega
  · congr 1
    apply UInt8.toNat_inj.1
    have := m.toNat_lt
    simp [h1]
    omega

theorem ksub_one_u64 (m : UInt64) (h : m ≠ 0) :
    KayoInt.kSub m 1 = .ok (m - 1) ∧ (m - 1).toNat + 1 = m.toNat := by
  have h0 : m.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.1 h')
  have h1 : (m - 1).toNat = m.toNat - 1 :=
    UInt64.toNat_sub_of_le m 1 (UInt64.le_iff_toNat_le.2 (by simp; omega))
  refine ⟨?_, by omega⟩
  simp only [KayoInt.kSub]
  split
  · rename_i hlt
    simp at hlt
    omega
  · congr 1
    apply UInt64.toNat_inj.1
    have := m.toNat_lt
    simp [h1]
    omega

theorem tail_zero (lo hi b : UInt8) (w : List UInt8) :
    utf8TailMatch lo hi 0 (b :: w) = true ↔ lo ≤ b ∧ b ≤ hi ∧ w = [] := by
  cases w <;> simp [utf8TailMatch]

theorem tail_succ (lo hi b : UInt8) (n : Nat) (w : List UInt8) :
    utf8TailMatch lo hi (n + 1) (b :: w) = true ↔
      lo ≤ b ∧ b ≤ hi ∧ utf8TailMatch 0x80 0xBF n w = true := by
  cases w <;> simp [utf8TailMatch, isUtf8Tail] <;> grind

theorem tail_range (lo hi b : UInt8) (n : Nat) (w : List UInt8)
    (h : utf8TailMatch lo hi n (b :: w) = true) : lo ≤ b ∧ b ≤ hi := by
  simp [utf8TailMatch] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem tail_length (lo hi : UInt8) (n : Nat) (w : List UInt8)
    (h : utf8TailMatch lo hi n w = true) : w.length = n + 1 := by
  cases w with
  | nil => simp [utf8TailMatch] at h
  | cons b w =>
    simp [utf8TailMatch] at h
    simp [h.1.2]

theorem ofNat_len_eq_zero (l : List (List UInt8)) (h : l.length < UInt64.size) :
    (UInt64.ofNat l.length == 0) = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have : UInt64.ofNat (x :: xs).length ≠ 0 := by
      intro h'
      have := congrArg UInt64.toNat h'
      simp [UInt64.size] at this h
      omega
    simpa using this

theorem mb_except_eq (excl : List (List UInt8)) (b : UInt8) (sub : List (List UInt8))
    (h : __kayo_fn_re_filter_byte_prefix excl b = .ok sub) :
    __kayo_fn_re_deriv_utf8_mb_except excl b = .ok (match utf8Lead b with
      | some (lo, hi, more) => __kayo_fn_re_utf8_mb_step lo hi (UInt8.ofNat more) sub
      | none => []) := by
  simp only [__kayo_fn_re_deriv_utf8_mb_except, h, utf8Lead, kres_pure, kres_bind_ok, kres_lift,
    and_ite, or_ite, ge_iff_le]
  by_cases c1 : 194 ≤ b ∧ b ≤ 223
  · simp [c1]
  by_cases c2 : b = 224
  · simp [c2]
  by_cases c3 : 225 ≤ b ∧ b ≤ 236 ∨ 238 ≤ b ∧ b ≤ 239
  · simp [c1, c2, c3]
  by_cases c4 : b = 237
  · simp [c4]
  by_cases c5 : b = 240
  · simp [c5]
  by_cases c6 : 241 ≤ b ∧ b ≤ 243
  · simp [c1, c2, c3, c4, c5, c6]
  by_cases c7 : b = 244
  · simp [c7]
  simp [c1, c2, c3, c4, c5, c6, c7]

theorem lead_more_le (b : UInt8) : ∀ t, utf8Lead b = some t → t.2.2 ≤ 2 := by
  revert b
  decide

theorem mb_step_spec (lo hi more : UInt8) (sub : List (List UInt8))
    (hlen : sub.length < UInt64.size) (hwf : ∀ e, e ∈ sub → e.length ≤ more.toNat + 1) :
    (∀ x, x ∈ __kayo_fn_re_utf8_mb_step lo hi more sub → WellFormed x) ∧
      ∀ pre w post, (∃ x, x ∈ __kayo_fn_re_utf8_mb_step lo hi more sub ∧ Denotes x pre w post) ↔
        (utf8TailMatch lo hi more.toNat w = true ∧ w ∉ sub) := by
  cases sub with
  | nil => simp [__kayo_fn_re_utf8_mb_step, Id.run, pure, WellFormed, Denotes]
  | cons e es =>
    have hz := ofNat_len_eq_zero (e :: es) hlen
    simp only [List.isEmpty_cons] at hz
    simp only [__kayo_fn_re_utf8_mb_step, Id.run, hz]
    simpa [pure, WellFormed, Denotes] using ⟨hlen, by simpa using hwf⟩

theorem mb_except_spec (excl : List (List UInt8)) (hlen : excl.length < UInt64.size)
    (hwf : ∀ e, e ∈ excl → isUtf8Mb e = true) (b : UInt8) (pre : List UInt8) :
    ∃ ds, __kayo_fn_re_deriv_utf8_mb_except excl b = .ok ds ∧ (∀ x, x ∈ ds → WellFormed x) ∧
      ∀ w post, (isUtf8Mb (b :: w) = true ∧ b :: w ∉ excl) ↔
        ∃ x, x ∈ ds ∧ Denotes x pre w post := by
  obtain ⟨sub, hsub, hmem, hl⟩ := filter_spec excl b
  refine ⟨_, mb_except_eq excl b sub hsub, ?_⟩
  cases hlead : utf8Lead b with
  | none => simp [isUtf8Mb, hlead]
  | some t =>
    obtain ⟨lo, hi, more⟩ := t
    have hm : (UInt8.ofNat more).toNat = more := by
      have := lead_more_le b _ hlead
      simp at this ⊢
      omega
    have hsubwf : ∀ e, e ∈ sub → e.length ≤ (UInt8.ofNat more).toNat + 1 := by
      intro e he
      have := hwf _ ((hmem e).1 he)
      simp only [isUtf8Mb, hlead] at this
      rw [hm, tail_length _ _ _ _ this]
      omega
    obtain ⟨h1, h2⟩ := mb_step_spec lo hi (UInt8.ofNat more) sub (Nat.lt_of_le_of_lt hl hlen) hsubwf
    refine ⟨h1, fun w post => ?_⟩
    rw [h2 pre w post, hm, hmem]
    simp [isUtf8Mb, hlead]

theorem den_seq_byte_nil (c : UInt8) (r : Re) (pre post : List UInt8) :
    ¬ Denotes (.Seq (.Byte c) r) pre [] post := by
  rintro ⟨w1, w2, h, h1, _⟩
  cases (h1 : w1 = [c])
  cases h

theorem den_seq_byte_cons (c : UInt8) (r : Re) (pre : List UInt8) (x : UInt8) (w post : List UInt8) :
    Denotes (.Seq (.Byte c) r) pre (x :: w) post ↔ x = c ∧ Denotes r (pre ++ [c]) w post := by
  constructor
  · rintro ⟨w1, w2, h, h1, h2⟩
    cases (h1 : w1 = [c])
    cases h
    exact ⟨rfl, h2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨[x], w, rfl, rfl, h⟩

theorem den_seq_class_nil (neg : Bool) (rs : List (UInt8 × UInt8)) (r : Re) (pre post : List UInt8) :
    ¬ Denotes (.Seq (.Class neg rs) r) pre [] post := by
  rintro ⟨w1, w2, h, ⟨x, rfl, _⟩, _⟩
  cases h

theorem den_seq_class_cons (neg : Bool) (rs : List (UInt8 × UInt8)) (r : Re) (pre : List UInt8)
    (x : UInt8) (w post : List UInt8) :
    Denotes (.Seq (.Class neg rs) r) pre (x :: w) post ↔
      classMatch neg rs x = true ∧ Denotes r (pre ++ [x]) w post := by
  constructor
  · rintro ⟨w1, w2, h, ⟨y, rfl, hy⟩, h2⟩
    cases h
    exact ⟨hy, h2⟩
  · rintro ⟨hx, h⟩
    exact ⟨[x], w, rfl, ⟨x, rfl, hx⟩, h⟩


theorem ws_range (b lo hi m : UInt8) (n : Nat) (pre pre' : List UInt8)
    (hl : utf8Lead b = some (lo, hi, n)) (hm : m.toNat = n)
    (hw : ∀ w, b :: w ∉ utf8WhiteSpace)
    (hd : __kayo_fn_re_deriv_utf8_ws false b = [Re.Utf8Tail lo hi m]) :
    (∀ x, x ∈ __kayo_fn_re_deriv_utf8_ws false b → WellFormed x) ∧
      ∀ w post, Denotes (.Utf8Ws false) pre' (b :: w) post ↔
        ∃ x, x ∈ __kayo_fn_re_deriv_utf8_ws false b ∧ Denotes x pre w post := by
  simp [Denotes, isUtf8Mb, hl, hw, hd, WellFormed, hm]

local macro "ws_branch" : tactic => `(tactic|
  (refine ⟨by simp [__kayo_fn_re_deriv_utf8_ws, Id.run, pure, bind, WellFormed], fun w post => ?_⟩
   rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩ <;>
     simp [__kayo_fn_re_deriv_utf8_ws, Id.run, pure, bind, ↓den_seq_byte_nil, ↓den_seq_class_nil,
       ↓den_seq_byte_cons, ↓den_seq_class_cons, Denotes, isUtf8Mb, utf8Lead, utf8TailMatch,
       utf8WhiteSpace, classMatch, byteInRanges, isUtf8Tail] <;>
     grind))

theorem ws_spec (ws : Bool) (b : UInt8) (pre pre' : List UInt8) :
    (∀ x, x ∈ __kayo_fn_re_deriv_utf8_ws ws b → WellFormed x) ∧
      ∀ w post, Denotes (.Utf8Ws ws) pre' (b :: w) post ↔
        ∃ x, x ∈ __kayo_fn_re_deriv_utf8_ws ws b ∧ Denotes x pre w post := by
  cases ws with
  | true =>
    by_cases h1 : b = 194
    · subst h1; ws_branch
    by_cases h2 : b = 225
    · subst h2; ws_branch
    by_cases h3 : b = 226
    · subst h3; ws_branch
    by_cases h4 : b = 227
    · subst h4; ws_branch
    have hd : __kayo_fn_re_deriv_utf8_ws true b = [] := by
      simp [__kayo_fn_re_deriv_utf8_ws, Id.run, pure, *]
    simp [Denotes, utf8WhiteSpace, *]
  | false =>
    by_cases h1 : b = 194
    · subst h1; ws_branch
    by_cases h2 : 195 ≤ b ∧ b ≤ 223
    · refine ws_range b 128 191 0 0 pre pre' ?_ rfl ?_ ?_
      · simp only [utf8Lead]; grind
      · intro w; simp [utf8WhiteSpace]; grind
      · simp [__kayo_fn_re_deriv_utf8_ws, Id.run, pure, bind]; grind
    by_cases h3 : b = 224
    · subst h3; ws_branch
    by_cases h4 : b = 225
    · subst h4; ws_branch
    by_cases h5 : b = 226
    · subst h5; ws_branch
    by_cases h6 : b = 227
    · subst h6; ws_branch
    by_cases h7 : 228 ≤ b ∧ b ≤ 236 ∨ 238 ≤ b ∧ b ≤ 239
    · refine ws_range b 128 191 1 1 pre pre' ?_ rfl ?_ ?_
      · simp only [utf8Lead]; grind
      · intro w; simp [utf8WhiteSpace]; grind
      · simp [__kayo_fn_re_deriv_utf8_ws, Id.run, pure, bind]; grind
    by_cases h8 : b = 237
    · subst h8; ws_branch
    by_cases h9 : b = 240
    · subst h9; ws_branch
    by_cases h10 : 241 ≤ b ∧ b ≤ 243
    · refine ws_range b 128 191 2 2 pre pre' ?_ rfl ?_ ?_
      · simp only [utf8Lead]; grind
      · intro w; simp [utf8WhiteSpace]; grind
      · simp [__kayo_fn_re_deriv_utf8_ws, Id.run, pure, bind]; grind
    by_cases h11 : b = 244
    · subst h11; ws_branch
    have hl : utf8Lead b = none := by
      simp only [utf8Lead]; grind
    have hd : __kayo_fn_re_deriv_utf8_ws false b = [] := by
      simp [__kayo_fn_re_deriv_utf8_ws, Id.run, pure, bind]; grind
    simp [hd, Denotes, isUtf8Mb, hl]

def DerivOK (r : Re) (ds : List Re) (pre : List UInt8) (b : UInt8) : Prop :=
  (∀ x, x ∈ ds → WellFormed x) ∧
    ∀ w post, Denotes r pre (b :: w) post ↔ ∃ x, x ∈ ds ∧ Denotes x (pre ++ [b]) w post

theorem nullable_next (r : Re) (hwf : WellFormed r) (pre : List UInt8) (b : UInt8) :
    ∃ v, __kayo_fn_re_nullable_at r pre.isEmpty false (prevNonAscii pre) (decide (b ≥ 128))
        (prevWord pre) (__kayo_fn_re_is_word_byte b) = .ok v ∧
      ∀ rest, (v = true ↔ Denotes r pre [] (b :: rest)) := by
  have key : ∀ rest, __kayo_fn_re_nullable_at r pre.isEmpty (b :: rest).isEmpty (prevNonAscii pre)
      (nextNonAscii (b :: rest)) (prevWord pre) (nextWord (b :: rest)) =
      __kayo_fn_re_nullable_at r pre.isEmpty false (prevNonAscii pre) (decide (b ≥ 128))
        (prevWord pre) (__kayo_fn_re_is_word_byte b) := by
    intro rest
    rw [word_byte_eq]
    rfl
  obtain ⟨v, hv, _⟩ := nullable_spec r hwf pre [b]
  rw [key] at hv
  refine ⟨v, hv, fun rest => ?_⟩
  obtain ⟨v', hv', h'⟩ := nullable_spec r hwf pre (b :: rest)
  rw [key, hv] at hv'
  cases hv'
  exact h'

theorem seq_list_den (da : List Re) (tail : Re) (out : List Re)
    (h1 : ∀ y, y ∈ out → ∃ h, h ∈ da ∧ y = __kayo_fn_re_mk_seq h tail)
    (h2 : ∀ h, h ∈ da → __kayo_fn_re_mk_seq h tail = .Empty ∨ __kayo_fn_re_mk_seq h tail ∈ out)
    (pre w post : List UInt8) :
    (∃ x, x ∈ out ∧ Denotes x pre w post) ↔
      ∃ h, h ∈ da ∧ Denotes (.Seq h tail) pre w post := by
  constructor
  · rintro ⟨x, hx, hd⟩
    obtain ⟨h, hh, rfl⟩ := h1 x hx
    exact ⟨h, hh, (den_mk_seq _ _ _ _ _).1 hd⟩
  · rintro ⟨h, hh, hd⟩
    have hd' := (den_mk_seq _ _ _ _ _).2 hd
    rcases h2 h hh with he | he
    · rw [he] at hd'
      exact absurd hd' id
    · exact ⟨_, he, hd'⟩

theorem seq_list_wf (da : List Re) (tail : Re) (out : List Re)
    (h1 : ∀ y, y ∈ out → ∃ h, h ∈ da ∧ y = __kayo_fn_re_mk_seq h tail)
    (hda : ∀ x, x ∈ da → WellFormed x) (ht : WellFormed tail) :
    ∀ y, y ∈ out → WellFormed y := by
  intro y hy
  obtain ⟨h, hh, rfl⟩ := h1 y hy
  exact wf_mk_seq _ _ (hda h hh) ht

theorem union_den (acc xs out : List Re)
    (u1 : ∀ y, y ∈ out → y ∈ acc ∨ y ∈ xs) (u2 : ∀ y, y ∈ acc → y ∈ out)
    (u3 : ∀ y, y ∈ xs → y = .Empty ∨ y ∈ out) (pre w post : List UInt8) :
    (∃ x, x ∈ out ∧ Denotes x pre w post) ↔
      (∃ x, x ∈ acc ∧ Denotes x pre w post) ∨ ∃ x, x ∈ xs ∧ Denotes x pre w post := by
  constructor
  · rintro ⟨x, hx, hd⟩
    rcases u1 x hx with h | h
    · exact .inl ⟨x, h, hd⟩
    · exact .inr ⟨x, h, hd⟩
  · rintro (⟨x, hx, hd⟩ | ⟨x, hx, hd⟩)
    · exact ⟨x, u2 x hx, hd⟩
    · rcases u3 x hx with h | h
      · rw [h] at hd
        exact absurd hd id
      · exact ⟨x, h, hd⟩

theorem union_wf (acc xs out : List Re) (u1 : ∀ y, y ∈ out → y ∈ acc ∨ y ∈ xs)
    (ha : ∀ x, x ∈ acc → WellFormed x) (hx : ∀ x, x ∈ xs → WellFormed x) :
    ∀ y, y ∈ out → WellFormed y := by
  intro y hy
  rcases u1 y hy with h | h
  · exact ha y h
  · exact hx y h

theorem head_split (a : Re) (da : List Re) (pre : List UInt8) (b : UInt8)
    (hok : DerivOK a da pre b) (T : List UInt8 → List UInt8 → List UInt8 → Prop) (tail : Re)
    (hT : ∀ p w q, Denotes tail p w q ↔ T p w q) (w post : List UInt8) :
    (∃ h, h ∈ da ∧ Denotes (.Seq h tail) (pre ++ [b]) w post) ↔
      ∃ w1 w2, w = w1 ++ w2 ∧ Denotes a pre (b :: w1) (w2 ++ post) ∧ T (pre ++ b :: w1) w2 post := by
  constructor
  · rintro ⟨h, hh, w1, w2, rfl, d1, d2⟩
    exact ⟨w1, w2, rfl, (hok.2 w1 (w2 ++ post)).2 ⟨h, hh, d1⟩, by simpa using (hT _ _ _).1 d2⟩
  · rintro ⟨w1, w2, rfl, d1, d2⟩
    obtain ⟨h, hh, d⟩ := (hok.2 w1 _).1 d1
    exact ⟨h, hh, w1, w2, rfl, d, (hT _ _ _).2 (by simpa using d2)⟩

theorem seq_cons_split (a c : Re) (pre : List UInt8) (b : UInt8) (w post : List UInt8) :
    Denotes (.Seq a c) pre (b :: w) post ↔
      (Denotes a pre [] (b :: (w ++ post)) ∧ Denotes c pre (b :: w) post) ∨
        ∃ w1 w2, w = w1 ++ w2 ∧ Denotes a pre (b :: w1) (w2 ++ post) ∧
          Denotes c (pre ++ b :: w1) w2 post := by
  constructor
  · rintro ⟨w1, w2, h, ha, hc⟩
    cases w1 with
    | nil =>
      simp only [List.nil_append] at h
      subst h
      exact .inl ⟨by simpa using ha, by simpa using hc⟩
    | cons x w1 =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨w1, w2, rfl, ha, hc⟩
  · rintro (⟨ha, hc⟩ | ⟨w1, w2, rfl, ha, hc⟩)
    · exact ⟨[], b :: w, rfl, by simpa using ha, by simpa using hc⟩
    · exact ⟨b :: w1, w2, rfl, ha, hc⟩

theorem rep_tail (a : Re) (lo : UInt64) (hi : Option UInt64) (vn : Bool) (da : List Re)
    (hwf : WellFormed (.Rep a lo hi)) (hhi : hi ≠ some 0) :
    ∃ nmin tail,
      (∀ as pna pw b,
        __kayo_fn_re_nullable_at a as false pna (decide (b ≥ 128)) pw
          (__kayo_fn_re_is_word_byte b) = .ok vn →
        __kayo_fn_re_deriv a as pna pw b = .ok da →
        __kayo_fn_re_deriv (.Rep a lo hi) as pna pw b = __kayo_fn_re_seq_list da tail) ∧
      nmin = (if lo = 0 ∨ vn = true then 0 else lo.toNat - 1) ∧ WellFormed tail ∧
      ∀ p w q, Denotes tail p w q ↔
        ∃ j, nmin ≤ j ∧ (∀ m, hi = some m → j + 1 ≤ m.toNat) ∧ Iter (Denotes a) j p w q := by
  obtain ⟨hwfa, hwfb⟩ := hwf
  have hmin : ∃ nm : UInt64, ((if (lo == 0) = true then KayoRes.ok true else KayoRes.ok vn) >>=
      fun k => if k = true then KayoRes.ok (0 : UInt64) else KayoInt.kSub lo 1) = KayoRes.ok nm ∧
      nm.toNat = (if lo = 0 ∨ vn = true then 0 else lo.toNat - 1) := by
    by_cases hlo : lo = 0
    · exact ⟨0, by simp [hlo], by simp [hlo]⟩
    · cases vn with
      | true => exact ⟨0, by simp [hlo], by simp⟩
      | false =>
        obtain ⟨hk, hk'⟩ := ksub_one_u64 lo hlo
        exact ⟨lo - 1, by simp [hlo, hk], by simp [hlo]; omega⟩
  obtain ⟨nm, hnm, hnmv⟩ := hmin
  refine ⟨nm.toNat, ?_⟩
  cases hi with
  | none =>
    by_cases hz : nm = 0
    · refine ⟨__kayo_fn_re_mk_star a, ?_, hnmv, wf_mk_star a hwfa, fun p w q => ?_⟩
      · intro as pna pw b hvn hda
        simp only [__kayo_fn_re_deriv, hvn, hda, kres_pure, kres_bind_ok, kres_lift, hnm, hz]
      · rw [den_mk_star, hz]
        constructor
        · rintro ⟨n, h⟩
          exact ⟨n, by simp, by simp, h⟩
        · rintro ⟨n, _, _, h⟩
          exact ⟨n, h⟩
    · refine ⟨.Rep a nm none, ?_, hnmv, ⟨hwfa, by simp⟩, fun p w q => ?_⟩
      · intro as pna pw b hvn hda
        simp only [__kayo_fn_re_deriv, hvn, hda, kres_pure, kres_bind_ok, kres_lift, hnm]
        repeat' split
        all_goals first
          | rfl
          | (exfalso; simp_all; done)
      · simp [Denotes]
  | some m =>
    have hm : m ≠ 0 := fun h => hhi (by rw [h])
    obtain ⟨hk, hk'⟩ := ksub_one_u64 m hm
    have hle := UInt64.le_iff_toNat_le.1 (hwfb m rfl)
    by_cases hz : m - 1 = 0
    · refine ⟨.Eps, ?_, hnmv, trivial, fun p w q => ?_⟩
      · intro as pna pw b hvn hda
        simp only [__kayo_fn_re_deriv, hvn, hda, kres_pure, kres_bind_ok, kres_lift, hnm, hk, hz]
        repeat' split
        all_goals first
          | rfl
          | (exfalso; simp_all; done)
      · have hm1 : m.toNat = 1 := by
          have := congrArg UInt64.toNat hz
          simp at this
          omega
        constructor
        · intro h
          cases (h : w = [])
          refine ⟨0, ?_, ?_, .zero _ _⟩
          · rw [hnmv]
            split <;> omega
          · rintro m' ⟨⟩
            omega
        · rintro ⟨j, _, hj, h⟩
          have := hj m rfl
          have : j = 0 := by omega
          subst this
          cases h
          rfl
    · refine ⟨.Rep a nm (some (m - 1)), ?_, hnmv, ⟨hwfa, ?_⟩, fun p w q => ?_⟩
      · intro as pna pw b hvn hda
        simp only [__kayo_fn_re_deriv, hvn, hda, kres_pure, kres_bind_ok, kres_lift, hnm, hk]
        repeat' split
        all_goals first
          | rfl
          | (exfalso; simp_all; done)
      · rintro m' ⟨⟩
        apply UInt64.le_iff_toNat_le.2
        rw [hnmv]
        split <;> omega
      · simp only [Denotes]
        constructor
        · rintro ⟨j, h1, h2, h3⟩
          exact ⟨j, h1, by rintro m' ⟨⟩; have := h2 _ rfl; omega, h3⟩
        · rintro ⟨j, h1, h2, h3⟩
          exact ⟨j, h1, by rintro m' ⟨⟩; have := h2 _ rfl; omega, h3⟩

theorem deriv_spec (r : Re) (hwf : WellFormed r) (pre : List UInt8) (b : UInt8) :
    ∃ ds, __kayo_fn_re_deriv r pre.isEmpty (prevNonAscii pre) (prevWord pre) b = .ok ds ∧
      DerivOK r ds pre b := by
  have h0 : (0 : UInt8).toNat = 0 := rfl
  have hEps : ∀ w post, (∃ x, x ∈ [Re.Eps] ∧ Denotes x (pre ++ [b]) w post) ↔ w = [] := by
    simp [Denotes]
  have hNil : ∀ w post, (∃ x, x ∈ ([] : List Re) ∧ Denotes x (pre ++ [b]) w post) ↔ False := by
    simp
  induction r with
  | Empty | Eps | StartAnchor | EndAnchor | WordBoundary _ =>
    exact ⟨[], by simp [__kayo_fn_re_deriv], by simp, fun w post => by simp [Denotes]⟩
  | Byte c =>
    by_cases h : b = c
    · exact ⟨[.Eps], by simp [__kayo_fn_re_deriv, h], by simp [WellFormed],
        fun w post => by simp [Denotes, h]⟩
    · exact ⟨[], by simp [__kayo_fn_re_deriv, h], by simp, fun w post => by simp [Denotes, h]⟩
  | Class neg rs =>
    cases hc : classMatch neg rs b with
    | true =>
      refine ⟨[.Eps], by simp [__kayo_fn_re_deriv, class_match_eq, hc], by simp [WellFormed],
        fun w post => ?_⟩
      simp only [Denotes, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨x, hx, _⟩
        cases hx
        rfl
      · intro hw
        exact ⟨b, by rw [hw], hc⟩
    | false =>
      exact ⟨[], by simp [__kayo_fn_re_deriv, class_match_eq, hc], by simp,
        fun w post => by simp [Denotes, hc]⟩
  | Utf8Ws ws =>
    exact ⟨_, by simp [__kayo_fn_re_deriv], ws_spec ws b (pre ++ [b]) pre⟩
  | Utf8Mb =>
    obtain ⟨ds, hds, h1, h2⟩ := mb_except_spec [] (by decide) (by simp) b (pre ++ [b])
    exact ⟨ds, by simp [__kayo_fn_re_deriv, hds], h1, fun w post => by
      rw [← h2 w post]
      simp [Denotes]⟩
  | Utf8MbExcept excl =>
    obtain ⟨ds, hds, h1, h2⟩ := mb_except_spec excl hwf.1 hwf.2 b (pre ++ [b])
    exact ⟨ds, by simp [__kayo_fn_re_deriv, hds], h1, fun w post => by
      rw [← h2 w post]
      simp [Denotes]⟩
  | Utf8Tail lo hi more =>
    by_cases hr : lo ≤ b ∧ b ≤ hi
    · by_cases hm : more = 0
      · subst hm
        exact ⟨[.Eps], by simp [__kayo_fn_re_deriv, hr], by simp [WellFormed],
          fun w post => by simp [Denotes, h0, tail_zero, hr]⟩
      · obtain ⟨hk, hk'⟩ := ksub_one_u8 more hm
        refine ⟨[.Utf8Tail 128 191 (more - 1)], by simp [__kayo_fn_re_deriv, hr, hm, hk],
          by simp [WellFormed], fun w post => ?_⟩
        simp only [Denotes]
        rw [← hk', tail_succ]
        simp [hr]
        rfl
    · refine ⟨[], by simp [__kayo_fn_re_deriv, and_ite', hr], by simp, fun w post => ?_⟩
      simp only [Denotes]
      constructor
      · intro h
        exact absurd (tail_range _ _ _ _ _ h) hr
      · simp
  | Utf8TailExcept lo hi more excl =>
    obtain ⟨hlen, hlb⟩ := hwf
    obtain ⟨sub, hsub, hmem, hl⟩ := filter_spec excl b
    have hsl : sub.length < UInt64.size := Nat.lt_of_le_of_lt hl hlen
    by_cases hr : lo ≤ b ∧ b ≤ hi
    · by_cases hm : more = 0
      · subst hm
        cases sub with
        | nil =>
          refine ⟨[.Eps], by simp [__kayo_fn_re_deriv, hr, hsub], by simp [WellFormed],
            fun w post => ?_⟩
          have hnb : [b] ∉ excl := fun h => by simpa using (hmem []).2 h
          rw [hEps]
          simp only [Denotes, h0, tail_zero]
          constructor
          · rintro ⟨⟨_, _, hw⟩, _⟩
            exact hw
          · intro hw
            subst hw
            exact ⟨⟨hr.1, hr.2, rfl⟩, hnb⟩
        | cons e es =>
          have hz : ¬ UInt64.ofNat es.length + 1 = 0 := by
            simpa using ofNat_len_eq_zero (e :: es) hsl
          refine ⟨[], by simp [__kayo_fn_re_deriv, hr, hsub, hz], by simp, fun w post => ?_⟩
          rw [hNil]
          simp only [Denotes, h0, tail_zero]
          constructor
          · rintro ⟨⟨_, _, hw⟩, hn⟩
            subst hw
            have he : b :: e ∈ excl := (hmem e).1 (by simp)
            have := hlb _ he
            simp at this
            subst this
            exact absurd he hn
          · exact False.elim
      · obtain ⟨hk, hk'⟩ := ksub_one_u8 more hm
        have hsubwf : ∀ e, e ∈ sub → e.length ≤ (more - 1).toNat + 1 := by
          intro e he
          have := hlb _ ((hmem e).1 he)
          simp at this
          omega
        obtain ⟨h1, h2⟩ := mb_step_spec 128 191 (more - 1) sub hsl hsubwf
        refine ⟨_, by simp [__kayo_fn_re_deriv, hr, hm, hk, hsub], h1, fun w post => ?_⟩
        rw [h2]
        simp only [Denotes]
        rw [← hk', tail_succ, hmem]
        simp [hr]
    · refine ⟨[], by simp [__kayo_fn_re_deriv, and_ite', hr], by simp, fun w post => ?_⟩
      simp only [Denotes]
      constructor
      · rintro ⟨h, _⟩
        exact absurd (tail_range _ _ _ _ _ h) hr
      · simp
  | Alt a c iha ihc =>
    obtain ⟨da, hda, hoka⟩ := iha hwf.1
    obtain ⟨dc, hdc, hokc⟩ := ihc hwf.2
    obtain ⟨out, ho, u1, u2, u3⟩ := union_spec da dc
    refine ⟨out, by simp [__kayo_fn_re_deriv, hda, hdc, ho],
      union_wf da dc out u1 hoka.1 hokc.1, fun w post => ?_⟩
    rw [union_den da dc out u1 u2 u3, ← hoka.2, ← hokc.2]
    rfl
  | Seq a c iha ihc =>
    obtain ⟨da, hda, hoka⟩ := iha hwf.1
    obtain ⟨dc, hdc, hokc⟩ := ihc hwf.2
    obtain ⟨vn, hvn, hnull⟩ := nullable_next a hwf.1 pre b
    obtain ⟨d1, hd1, s1, s2⟩ := seq_list_spec da c
    have hd1wf := seq_list_wf da c d1 s1 hoka.1 hwf.2
    have hsplit := fun w post => (seq_list_den da c d1 s1 s2 (pre ++ [b]) w post).trans
      (head_split a da pre b hoka (Denotes c) c (fun _ _ _ => Iff.rfl) w post)
    cases vn with
    | false =>
      refine ⟨d1, by simp [__kayo_fn_re_deriv, hda, hd1, hvn], hd1wf, fun w post => ?_⟩
      rw [hsplit, seq_cons_split]
      constructor
      · rintro (⟨ha, _⟩ | h)
        · exact absurd ((hnull _).2 ha) (by simp)
        · exact h
      · exact .inr
    | true =>
      obtain ⟨out, ho, u1, u2, u3⟩ := union_spec d1 dc
      refine ⟨out, by simp [__kayo_fn_re_deriv, hda, hd1, hvn, hdc, ho],
        union_wf d1 dc out u1 hd1wf hokc.1, fun w post => ?_⟩
      rw [union_den d1 dc out u1 u2 u3, hsplit, seq_cons_split, ← hokc.2]
      constructor
      · rintro (⟨_, hc⟩ | h)
        · exact .inr hc
        · exact .inl h
      · rintro (h | hc)
        · exact .inr h
        · exact .inl ⟨(hnull _).1 rfl, hc⟩
  | Star a iha =>
    obtain ⟨da, hda, hoka⟩ := iha hwf
    obtain ⟨out, ho, s1, s2⟩ := seq_list_spec da (.Star a)
    refine ⟨out, by simp [__kayo_fn_re_deriv, hda, ho], seq_list_wf da _ out s1 hoka.1 hwf,
      fun w post => ?_⟩
    rw [seq_list_den da _ out s1 s2,
      head_split a da pre b hoka (fun p w q => ∃ n, Iter (Denotes a) n p w q) _
        (fun _ _ _ => Iff.rfl)]
    constructor
    · rintro ⟨n, hit⟩
      obtain ⟨e, j, w1, w2, _, _, hw, hp, hi⟩ := iter_cons_inv hit rfl
      exact ⟨w1, w2, hw, hp, j, hi⟩
    · rintro ⟨w1, w2, rfl, hp, j, hi⟩
      exact ⟨j + 1, .succ (w1 := b :: w1) hp hi⟩
  | Plus a iha =>
    obtain ⟨da, hda, hoka⟩ := iha hwf
    obtain ⟨out, ho, s1, s2⟩ := seq_list_spec da (.Star a)
    refine ⟨out, by simp [__kayo_fn_re_deriv, hda, ho], seq_list_wf da _ out s1 hoka.1 hwf,
      fun w post => ?_⟩
    rw [seq_list_den da _ out s1 s2,
      head_split a da pre b hoka (fun p w q => ∃ n, Iter (Denotes a) n p w q) _
        (fun _ _ _ => Iff.rfl)]
    constructor
    · rintro ⟨n, hit⟩
      obtain ⟨e, j, w1, w2, _, _, hw, hp, hi⟩ := iter_cons_inv hit rfl
      exact ⟨w1, w2, hw, hp, j, hi⟩
    · rintro ⟨w1, w2, rfl, hp, j, hi⟩
      exact ⟨j, .succ (w1 := b :: w1) hp hi⟩
  | Rep a lo hi iha =>
    obtain ⟨da, hda, hoka⟩ := iha hwf.1
    by_cases hhi : hi = some 0
    · subst hhi
      refine ⟨[], by simp [__kayo_fn_re_deriv], by simp, fun w post => ?_⟩
      constructor
      · rintro ⟨n, _, hn, hit⟩
        have := hn 0 rfl
        have : n = 0 := by simpa using this
        subst this
        cases hit
      · simp
    · obtain ⟨vn, hvn, hnull⟩ := nullable_next a hwf.1 pre b
      obtain ⟨nmin, tail, heq, hnmin, htwf, htail⟩ := rep_tail a lo hi vn da hwf hhi
      obtain ⟨out, ho, s1, s2⟩ := seq_list_spec da tail
      refine ⟨out, by rw [heq _ _ _ _ hvn hda, ho], seq_list_wf da _ out s1 hoka.1 htwf,
        fun w post => ?_⟩
      rw [seq_list_den da _ out s1 s2, head_split a da pre b hoka _ _ htail]
      have hle : ∀ m, hi = some m → lo.toNat ≤ m.toNat :=
        fun m hm => UInt64.le_iff_toNat_le.1 (hwf.2 m hm)
      constructor
      · rintro ⟨n, hn1, hn2, hit⟩
        obtain ⟨e, j, w1, w2, hn, he, hw, hp, hi'⟩ := iter_cons_inv hit rfl
        refine ⟨w1, w2, hw, hp, j, ?_, ?_, hi'⟩
        · rw [hnmin]
          split
          · omega
          · rename_i hc
            have he0 : e = 0 := by
              apply Classical.byContradiction
              intro hne
              exact hc (.inr ((hnull _).2 (he hne)))
            omega
        · intro m hm
          have := hn2 m hm
          omega
      · rintro ⟨w1, w2, rfl, hp, j, hj1, hj2, hi'⟩
        have hbase : Iter (Denotes a) (j + 1) pre (b :: w1 ++ w2) post := .succ hp hi'
        by_cases hc : lo = 0 ∨ vn = true
        · rcases hc with hc | hc
          · exact ⟨j + 1, by simp [hc], hj2, hbase⟩
          · have hp0 : Denotes a pre [] ((b :: w1 ++ w2) ++ post) := (hnull _).1 hc
            refine ⟨j + 1 + (lo.toNat - (j + 1)), by omega, ?_, iter_pad hp0 hbase _⟩
            intro m hm
            have := hj2 m hm
            have := hle m hm
            omega
        · rw [hnmin] at hj1
          simp only [hc, ↓reduceIte] at hj1
          exact ⟨j + 1, by omega, hj2, hbase⟩

theorem byteArray_size (bs : ByteArray) : bs.size = bs.data.toList.length := by
  cases bs
  rfl

theorem byteArray_get! (bs : ByteArray) (i : Nat) (h : i < bs.data.toList.length) :
    bs.get! i = bs.data.toList[i] := by
  cases bs with
  | mk data =>
    show data[i]! = _
    rw [getElem!_pos data i (by simpa using h)]
    simp

theorem toList_loop (bs : ByteArray) (n : Nat) :
    ∀ (i : Nat) (r : List UInt8), bs.size - i = n → i ≤ bs.size →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction n with
  | zero =>
    intro i r hn hi
    have : i = bs.size := by omega
    subst this
    unfold ByteArray.toList.loop
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [List.drop_of_length_le (Nat.le_of_eq (byteArray_size bs).symm)]
    simp
  | succ n ih =>
    intro i r hn hi
    have hlt : i < bs.size := by omega
    have hlt' : i < bs.data.toList.length := by rw [← byteArray_size]; exact hlt
    unfold ByteArray.toList.loop
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) _ (by omega) (by omega), List.drop_eq_getElem_cons hlt', byteArray_get! bs i hlt']
    simp

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using toList_loop bs bs.size 0 [] rfl (Nat.zero_le _)

theorem byte_at_eq (s : String) (idx : UInt64) :
    kayoStrByteAt s idx = s.toUTF8.toList[idx.toNat]? := by
  rw [byteArray_toList]
  unfold kayoStrByteAt
  simp only
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by rw [← byteArray_size]; exact h)]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by rw [← byteArray_size]; omega)]

theorem len_eq (s : String) (h : s.utf8ByteSize < UInt64.size) :
    (UInt64.ofNat s.utf8ByteSize).toNat = s.toUTF8.toList.length := by
  rw [byteArray_toList, ← byteArray_size]
  have : s.toUTF8.size = s.utf8ByteSize := rfl
  rw [this]
  simp [UInt64.size] at h ⊢
  omega

theorem kadd_one_u64 (x a : UInt64) (h : KayoInt.kAdd x 1 = .ok a) :
    a = x + 1 ∧ a.toNat = x.toNat + 1 := by
  simp only [KayoInt.kAdd] at h
  split at h
  · cases h
  · rename_i hle
    cases h
    have : x.toNat + 1 < 2 ^ 64 := by
      simp at hle
      omega
    have h1 : (UInt64.ofNat (x.toNat + (1 : UInt64).toNat)).toNat = x.toNat + 1 := by
      simp
      omega
    exact ⟨UInt64.toNat_inj.1 (by rw [h1, UInt64.toNat_add]; simp; omega), h1⟩

theorem deriv_set_spec (rs : List Re) (pre : List UInt8) (b : UInt8) (acc : List Re)
    (hrs : ∀ x, x ∈ rs → WellFormed x) (hacc : ∀ x, x ∈ acc → WellFormed x) :
    ∃ out, __kayo_fn_re_deriv_set rs pre.isEmpty (prevNonAscii pre) (prevWord pre) b acc = .ok out ∧
      (∀ x, x ∈ out → WellFormed x) ∧
      ∀ w post, (∃ x, x ∈ out ∧ Denotes x (pre ++ [b]) w post) ↔
        (∃ x, x ∈ acc ∧ Denotes x (pre ++ [b]) w post) ∨ ∃ x, x ∈ rs ∧ Denotes x pre (b :: w) post := by
  induction rs generalizing acc with
  | nil => exact ⟨acc, by simp [__kayo_fn_re_deriv_set], hacc, by simp⟩
  | cons h rest ih =>
    obtain ⟨dh, hdh, hok⟩ := deriv_spec h (hrs h (by simp)) pre b
    obtain ⟨u, hu, u1, u2, u3⟩ := union_spec acc dh
    obtain ⟨out, ho, hwfo, hsem⟩ :=
      ih u (fun x hx => hrs x (by simp [hx])) (union_wf acc dh u u1 hacc hok.1)
    refine ⟨out, by simp [__kayo_fn_re_deriv_set, hdh, hu, ho], hwfo, fun w post => ?_⟩
    rw [hsem, union_den acc dh u u1 u2 u3, ← hok.2]
    simp [or_assoc]

theorem any_nullable_spec (rs : List Re) (pre post : List UInt8)
    (hrs : ∀ x, x ∈ rs → WellFormed x) :
    ∃ v, __kayo_fn_re_any_nullable_at rs pre.isEmpty post.isEmpty (prevNonAscii pre)
        (nextNonAscii post) (prevWord pre) (nextWord post) = .ok v ∧
      (v = true ↔ ∃ x, x ∈ rs ∧ Denotes x pre [] post) := by
  induction rs with
  | nil => exact ⟨false, by simp [__kayo_fn_re_any_nullable_at], by simp⟩
  | cons h rest ih =>
    obtain ⟨vh, hvh, hh⟩ := nullable_spec h (hrs h (by simp)) pre post
    obtain ⟨vt, hvt, ht⟩ := ih (fun x hx => hrs x (by simp [hx]))
    refine ⟨vh || vt, by cases vh <;> simp [__kayo_fn_re_any_nullable_at, hvh, hvt], ?_⟩
    simp [hh, ht]

def Inv (r : Re) (quit : Bool) (bytes : List UInt8) (st : ReStepState) : Prop :=
  ∃ pre rest, bytes = pre ++ rest ∧ st.idx.toNat = pre.length ∧
    st.prev_non_ascii = prevNonAscii pre ∧ st.prev_w = prevWord pre ∧
    (∀ x, x ∈ st.rs → WellFormed x) ∧ (quit = true → ∀ x, x ∈ pre → isNonAscii x = false) ∧
    ((∃ x, x ∈ st.rs ∧ Denotes x pre rest []) ↔ Denotes r [] bytes [])

def StepOK (r : Re) (quit : Bool) (bytes : List UInt8) (st : ReStepState) (n : Nat) :
    ReStepRes → Prop
  | .Done v => (v = true ↔ Matches quit r bytes)
  | .More st' =>
    Inv r quit bytes st' ∧ st'.idx.toNat = st.idx.toNat + n ∧ st'.idx.toNat ≤ bytes.length

theorem step_one_spec (r : Re) (quit : Bool) (s : String) (len : UInt64) (st : ReStepState)
    (res : ReStepRes) (bytes : List UInt8)
    (hbytes : ∀ idx : UInt64, kayoStrByteAt s idx = bytes[idx.toNat]?)
    (hlen : len.toNat = bytes.length) (hinv : Inv r quit bytes st)
    (h : __kayo_fn_re_step_one quit s len st = .ok res) :
    StepOK r quit bytes st 1 res := by
  obtain ⟨rs, pna, pw, idx⟩ := st
  obtain ⟨pre, rest, hb, hidx, hpna, hpw, hwf, hasc, hsem⟩ := hinv
  simp only at hidx hpna hpw hwf hasc hsem
  subst hpna hpw
  have hstart : (idx == 0) = pre.isEmpty := by
    cases pre with
    | nil =>
      have : idx = 0 := UInt64.toNat_inj.1 (by simpa using hidx)
      simp [this]
    | cons p ps =>
      have : idx ≠ 0 := by
        intro h0
        rw [h0] at hidx
        simp at hidx
      simp [this]
  cases rs with
  | nil =>
    have : __kayo_fn_re_step_one quit s len ⟨[], prevNonAscii pre, prevWord pre, idx⟩ =
        .ok (.Done false) := by
      simp [__kayo_fn_re_step_one]
    rw [this] at h
    cases h
    show false = true ↔ _
    constructor
    · intro hf
      cases hf
    · rintro ⟨_, hd⟩
      simpa using hsem.2 hd
  | cons x xs =>
    by_cases hge : len ≤ idx
    · have hrest : rest = [] := by
        have h1 := UInt64.le_iff_toNat_le.1 hge
        have h2 := congrArg List.length hb
        simp at h2
        exact List.length_eq_zero_iff.1 (by omega)
      subst hrest
      obtain ⟨v, hv, hvs⟩ := any_nullable_spec (x :: xs) pre [] hwf
      have : __kayo_fn_re_step_one quit s len ⟨x :: xs, prevNonAscii pre, prevWord pre, idx⟩ =
          .ok (.Done v) := by
        rw [← hstart] at hv
        have hv' : __kayo_fn_re_any_nullable_at (x :: xs) (idx == 0) true (prevNonAscii pre) false
            (prevWord pre) false = .ok v := hv
        simp [__kayo_fn_re_step_one, hge, hv']
      rw [this] at h
      cases h
      show v = true ↔ _
      rw [hvs, hsem]
      simp only [List.append_nil] at hb
      constructor
      · intro hd
        exact ⟨fun hq => by rw [hb]; exact hasc hq, hd⟩
      · exact fun hm => hm.2
    · have hlt : idx.toNat < len.toNat := by
        have : ¬ len.toNat ≤ idx.toNat := fun h' => hge (UInt64.le_iff_toNat_le.2 h')
        omega
      cases rest with
      | nil =>
        have h2 := congrArg List.length hb
        simp at h2
        omega
      | cons b rest =>
        have hbyte : kayoStrByteAt s idx = some b := by
          rw [hbytes, hb, hidx]
          simp
        by_cases hq : quit = true ∧ 128 ≤ b
        · have : __kayo_fn_re_step_one quit s len ⟨x :: xs, prevNonAscii pre, prevWord pre, idx⟩ =
              .ok (.Done false) := by
            simp [__kayo_fn_re_step_one, hge, hbyte, hq.1, hq.2]
          rw [this] at h
          cases h
          show false = true ↔ _
          constructor
          · intro hf
            cases hf
          · rintro ⟨ha, _⟩
            have := ha hq.1 b (by rw [hb]; simp)
            simp [isNonAscii, hq.2] at this
        · obtain ⟨rs2, hrs2, hwf2, hsem2⟩ := deriv_set_spec (x :: xs) pre b [] hwf (by simp)
          rw [← hstart] at hrs2
          have hqf : (if quit = true then KayoRes.ok (decide (b ≥ 128)) else KayoRes.ok false) =
              KayoRes.ok false := by
            by_cases hq1 : quit = true
            · have : ¬ 128 ≤ b := fun h => hq ⟨hq1, h⟩
              simp [hq1, this]
            · simp [hq1]
          cases rs2 with
          | nil =>
            have : __kayo_fn_re_step_one quit s len
                ⟨x :: xs, prevNonAscii pre, prevWord pre, idx⟩ = .ok (.Done false) := by
              simp only [__kayo_fn_re_step_one, hbyte, hqf, hrs2, kres_pure, kres_bind_ok,
                kres_lift]
              simp [hge]
            rw [this] at h
            cases h
            show false = true ↔ _
            constructor
            · intro hf
              cases hf
            · rintro ⟨_, hd⟩
              have := (hsem2 rest []).2 (.inr (hsem.2 hd))
              simp at this
          | cons y ys =>
            have hadd : ∃ a, KayoInt.kAdd idx (1 : UInt64) = .ok a := by
              have := len.toNat_lt
              simp only [KayoInt.kAdd]
              split
              · rename_i hov
                simp at hov
                omega
              · exact ⟨_, rfl⟩
            obtain ⟨a, ha⟩ := hadd
            obtain ⟨_, hat⟩ := kadd_one_u64 idx a ha
            have : __kayo_fn_re_step_one quit s len
                ⟨x :: xs, prevNonAscii pre, prevWord pre, idx⟩ =
                .ok (.More ⟨y :: ys, decide (b ≥ 128), __kayo_fn_re_is_word_byte b, a⟩) := by
              simp only [__kayo_fn_re_step_one, hbyte, hqf, hrs2, kres_pure, kres_bind_ok,
                kres_lift, ha]
              simp [hge]
            rw [this] at h
            cases h
            refine ⟨⟨pre ++ [b], rest, by simp [hb], by simp [hat, hidx], ?_, ?_, hwf2, ?_, ?_⟩,
              hat, ?_⟩
            · simp [prevNonAscii, isNonAscii]
            · simp [prevWord, word_byte_eq]
            · intro hq1 z hz
              rcases List.mem_append.1 hz with hz | hz
              · exact hasc hq1 z hz
              · have hz : z = b := by simpa using hz
                subst hz
                have : ¬ 128 ≤ z := fun h => hq ⟨hq1, h⟩
                simp [isNonAscii, this]
            · rw [hsem2 rest [], ← hsem]
              simp
            · have h2 := congrArg List.length hb
              simp at h2
              simp only [hat, hidx]
              omega

theorem run_bind_ok {σ τ α β : Type} {x : KayoProg σ τ Empty α} {k : α → KayoProg σ τ Empty β}
    {f : σ → Outcome τ} {v : β} (h : (x >>= k).run f = .ok v) :
    ∃ a, x.run f = .ok a ∧ (k a).run f = .ok v := by
  rw [KayoProg.run_bind] at h
  cases hx : x.run f <;> rw [hx] at h
  · exact ⟨_, rfl, h⟩
  · cases h
  · cases h

theorem run_kLift_ok {σ τ α : Type} {x : KayoRes α} {f : σ → Outcome τ} {v : α}
    (h : (KayoLift.kLift x : KayoProg σ τ Empty α).run f = .ok v) : x = .ok v := by
  rw [KayoProg.run_kLift] at h
  cases x
  · cases h
    rfl
  · cases h

theorem drive_spec (r : Re) (quit : Bool) (s : String) (len : UInt64) (bytes : List UInt8)
    (hbytes : ∀ idx : UInt64, kayoStrByteAt s idx = bytes[idx.toNat]?)
    (hlen : len.toNat = bytes.length) :
    ∀ (k : Nat) (steps : UInt64) (st : ReStepState) (res : ReStepRes),
      __kayo_fn_re_step_drive_fuel k quit s len st steps = .ok res →
      Inv r quit bytes st → StepOK r quit bytes st (max 1 steps.toNat) res := by
  intro k
  induction k with
  | zero =>
    intro steps st res h
    rw [re_step_drive_zero] at h
    cases h
  | succ k ih =>
    intro steps st res h hinv
    rw [re_step_drive_succ] at h
    unfold __kayo_body_re_step_drive at h
    by_cases hs : steps ≤ 1
    · simp only [hs, decide_true, ↓reduceIte] at h
      have h1 := run_kLift_ok h
      have hmax : max 1 steps.toNat = 1 := by
        have := UInt64.le_iff_toNat_le.1 hs
        simp at this
        exact Nat.max_eq_left this
      rw [hmax]
      exact step_one_spec r quit s len st res bytes hbytes hlen hinv h1
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      have hs2 : 2 ≤ steps.toNat := by
        have : ¬ steps.toNat ≤ 1 := fun h' => hs (UInt64.le_iff_toNat_le.2 (by simpa using h'))
        omega
      obtain ⟨half, hh, h⟩ := run_bind_ok h
      have hh := run_kLift_ok hh
      have hhalf : half = steps / 2 := by
        simp [KayoInt.kDiv] at hh
        exact hh.symm
      have hhn : half.toNat = steps.toNat / 2 := by
        rw [hhalf, UInt64.toNat_div]
        rfl
      obtain ⟨r1, h1, h⟩ := run_bind_ok h
      rw [re_step_drive_request_run] at h1
      have ok1 := ih half st r1 h1 hinv
      cases r1 with
      | Done v =>
        dsimp only at h
        cases h
        exact ok1
      | More st2 =>
        dsimp only at h
        obtain ⟨rem, hr, h⟩ := run_bind_ok h
        have hr := run_kLift_ok hr
        have hrn : rem.toNat = steps.toNat - half.toNat := by
          simp only [KayoInt.kSub] at hr
          split at hr
          · cases hr
          · cases hr
            have := steps.toNat_lt
            simp
            omega
        rw [re_step_drive_request_run] at h
        obtain ⟨hinv2, hidx2, _⟩ := ok1
        have ok2 := ih rem st2 res h hinv2
        cases res with
        | Done v => exact ok2
        | More st3 =>
          obtain ⟨hinv3, hidx3, hle3⟩ := ok2
          refine ⟨hinv3, ?_, hle3⟩
          rw [hidx3, hidx2, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega),
            Nat.max_eq_right (by omega)]
          omega

theorem has_wb_eq (r : Re) : __kayo_fn_re_has_word_boundary r = hasWordBoundary r := by
  induction r with
  | Seq a b iha ihb | Alt a b iha ihb =>
    cases ha : hasWordBoundary a <;>
      simp [__kayo_fn_re_has_word_boundary, hasWordBoundary, Id.run, pure, iha, ihb, ha]
  | Star a iha | Plus a iha | Rep a _ _ iha =>
    simp [__kayo_fn_re_has_word_boundary, hasWordBoundary, Id.run, pure, iha]
  | _ => simp [__kayo_fn_re_has_word_boundary, hasWordBoundary, Id.run, pure]

theorem matches_compiled_iff (r : Re) (quit : Bool) (s : String) (b : Bool)
    (hwf : WellFormed r) (hsz : s.utf8ByteSize < UInt64.size)
    (h : __kayo_fn_re_matches_compiled (some (r, quit)) s = .ok b) :
    b = true ↔ Matches quit r s.toUTF8.toList := by
  have hlen := len_eq s hsz
  unfold __kayo_fn_re_matches_compiled at h
  dsimp only at h
  obtain ⟨res, hres, h⟩ := run_bind_ok h
  obtain ⟨a, ha, hres⟩ := run_bind_ok hres
  have ha := run_kLift_ok ha
  obtain ⟨_, hat⟩ := kadd_one_u64 _ a ha
  rw [KayoProg.run_lift] at hres
  have hinv : Inv r quit s.toUTF8.toList ⟨[r], false, false, 0⟩ :=
    ⟨[], s.toUTF8.toList, rfl, rfl, rfl, rfl, by simpa using hwf, by simp, by simp⟩
  have ok := drive_spec r quit s _ _ (byte_at_eq s) hlen defaultFuel a _ res hres hinv
  cases res with
  | Done v =>
    cases h
    exact ok
  | More st =>
    obtain ⟨_, hidx, hle⟩ := ok
    simp only [UInt64.toNat_zero] at hidx
    omega

theorem matches_compiled_none (s : String) :
    __kayo_fn_re_matches_compiled none s = .ok false := rfl

theorem compile_some (pat : String) (r : Re) (h : __kayo_fn_re_parse pat = .ok (some r)) :
    __kayo_fn_re_compile pat = .ok (some (r, hasWordBoundary r)) := by
  unfold __kayo_fn_re_compile
  rw [h, ← has_wb_eq]
  rfl

theorem compile_none (pat : String) (h : __kayo_fn_re_parse pat = .ok none) :
    __kayo_fn_re_compile pat = .ok none := by
  unfold __kayo_fn_re_compile
  rw [h]
  rfl

theorem matches_exact_eq (pat s : String) (c : Option (Re × Bool))
    (h : __kayo_fn_re_compile pat = .ok c) :
    __kayo_fn_re_matches_exact pat s = __kayo_fn_re_matches_compiled c s := by
  unfold __kayo_fn_re_matches_exact
  rw [h]
  exact (KayoProg.run_bind _ _ _).trans (KayoProg.run_lift _ _)

theorem matches_exact_iff (pat s : String) (r : Re) (b : Bool)
    (hparse : __kayo_fn_re_parse pat = .ok (some r)) (hwf : WellFormed r)
    (hsz : s.utf8ByteSize < UInt64.size) (h : __kayo_fn_re_matches_exact pat s = .ok b) :
    b = true ↔ Matches (hasWordBoundary r) r s.toUTF8.toList := by
  rw [matches_exact_eq pat s _ (compile_some pat r hparse)] at h
  exact matches_compiled_iff r _ s b hwf hsz h

theorem matches_exact_sound (pat s : String) (r : Re)
    (hparse : __kayo_fn_re_parse pat = .ok (some r)) (hwf : WellFormed r)
    (hsz : s.utf8ByteSize < UInt64.size) (h : __kayo_fn_re_matches_exact pat s = .ok true) :
    Matches (hasWordBoundary r) r s.toUTF8.toList :=
  (matches_exact_iff pat s r true hparse hwf hsz h).1 rfl

theorem matches_exact_complete (pat s : String) (r : Re)
    (hparse : __kayo_fn_re_parse pat = .ok (some r)) (hwf : WellFormed r)
    (hsz : s.utf8ByteSize < UInt64.size) (h : __kayo_fn_re_matches_exact pat s = .ok false) :
    ¬ Matches (hasWordBoundary r) r s.toUTF8.toList := by
  intro hm
  exact absurd ((matches_exact_iff pat s r false hparse hwf hsz h).2 hm) (by simp)

theorem matches_exact_invalid (pat s : String) (hparse : __kayo_fn_re_parse pat = .ok none) :
    __kayo_fn_re_matches_exact pat s = .ok false := by
  rw [matches_exact_eq pat s _ (compile_none pat hparse)]
  rfl

/--
info: 'RegexProofs.matches_compiled_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matches_compiled_iff

/--
info: 'RegexProofs.matches_exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matches_exact_iff

/--
info: 'RegexProofs.matches_exact_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matches_exact_sound

/--
info: 'RegexProofs.matches_exact_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms matches_exact_complete

section Sanity

private abbrev ab : Re := .Seq (.Byte 97) (.Byte 98)

example : __kayo_fn_re_parse "ab" = .ok (some ab) := rfl

example : Matches false ab "ab".toUTF8.toList :=
  matches_exact_sound "ab" "ab" ab rfl ⟨trivial, trivial⟩ (by decide) rfl

example : ¬ Matches false ab "ac".toUTF8.toList :=
  matches_exact_complete "ab" "ac" ab rfl ⟨trivial, trivial⟩ (by decide) rfl

example (s : String) (b : Bool) (hsz : s.utf8ByteSize < UInt64.size)
    (h : __kayo_fn_re_matches_exact "ab" s = .ok b) : b = true ↔ s.toUTF8.toList = [97, 98] := by
  rw [matches_exact_iff "ab" s ab b rfl ⟨trivial, trivial⟩ hsz h]
  constructor
  · rintro ⟨_, w1, w2, hw, h1, h2⟩
    cases (h1 : w1 = [97])
    cases (h2 : w2 = [98])
    exact hw
  · intro hw
    exact ⟨by simp [hasWordBoundary], [97], [98], hw, rfl, rfl⟩

end Sanity

end RegexProofs
