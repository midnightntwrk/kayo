import Spec.Types

open KayoSpec
namespace KoreProofs

variable {σ τ α β : Type}

theorem run_ok_bind (x : KayoProg σ τ Empty α) (k : α → KayoProg σ τ Empty β) (f : σ → Outcome τ)
    (a : α) (h : x.run f = .ok a) : (x >>= k).run f = (k a).run f := by
  rw [KayoProg.run_bind, h]

theorem run_bind_ok (x : KayoProg σ τ Empty α) (k : α → KayoProg σ τ Empty β) (f : σ → Outcome τ)
    (b : β) (h : (x >>= k).run f = .ok b) : ∃ a, x.run f = .ok a ∧ (k a).run f = .ok b := by
  rw [KayoProg.run_bind] at h
  cases hx : x.run f with
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  | refused c => rw [hx] at h; cases h
  | timeout => rw [hx] at h; cases h

theorem run_bind_outcome (x : KayoProg σ τ Empty α) (k : α → KayoProg σ τ Empty β)
    (f : σ → Outcome τ) : (x >>= k).run f = (x.run f >>= fun a => (k a).run f) := by
  rw [KayoProg.run_bind]
  cases x.run f <;> rfl

theorem outcome_bind_ok {o : Outcome α} {k : α → Outcome β} {b : β} :
    (o >>= k) = .ok b ↔ ∃ a, o = .ok a ∧ k a = .ok b := by
  cases o with
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  | refused c => exact ⟨fun h => (nomatch h), fun ⟨_, h1, _⟩ => (nomatch h1)⟩
  | timeout => exact ⟨fun h => (nomatch h), fun ⟨_, h1, _⟩ => (nomatch h1)⟩

theorem outcome_ok_bind (a : α) (k : α → Outcome β) : (Outcome.ok a >>= k) = k a := rfl

theorem outcome_pure (a : α) : (pure a : Outcome α) = .ok a := rfl

theorem run_map_fixed (g : α → KayoProg σ τ Empty α) (f : σ → Outcome τ) (xs acc : List α)
    (h : ∀ x ∈ xs, (g x).run f = .ok x) :
    (xs.foldlM (fun acc x => do let e ← g x; pure (acc ++ [e])) acc).run f = .ok (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, run_ok_bind _ _ _ (acc ++ [x])]
    · rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.append_assoc]; rfl
    · rw [run_ok_bind _ _ _ x (h x List.mem_cons_self)]; rfl

theorem run_map_ok (g : α → KayoProg σ τ Empty β) (f : σ → Outcome τ) (xs : List α)
    (acc ys : List β)
    (h : (xs.foldlM (fun acc x => do let e ← g x; pure (acc ++ [e])) acc).run f = .ok ys) :
    ∃ zs, ys = acc ++ zs ∧ ∀ z ∈ zs, ∃ x ∈ xs, (g x).run f = .ok z := by
  induction xs generalizing acc with
  | nil =>
    cases h
    exact ⟨[], (List.append_nil _).symm, fun _ hz => nomatch hz⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨acc', h1, h2⟩ := run_bind_ok _ _ _ _ h
    obtain ⟨z, hz, h3⟩ := run_bind_ok _ _ _ _ h1
    cases h3
    obtain ⟨zs, rfl, hzs⟩ := ih _ h2
    refine ⟨z :: zs, by rw [List.append_assoc]; rfl, ?_⟩
    intro w hw
    cases hw with
    | head => exact ⟨x, List.mem_cons_self, hz⟩
    | tail _ hw =>
      obtain ⟨y, hy, hyw⟩ := hzs w hw
      exact ⟨y, List.mem_cons_of_mem _ hy, hyw⟩

theorem run_fold_pure (step : β → α → β) (f : σ → Outcome τ) (xs : List α) (init : β) :
    (xs.foldlM (fun acc x => (pure (step acc x) : KayoProg σ τ Empty β)) init).run f
      = .ok (xs.foldl step init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => rw [List.foldlM_cons, run_ok_bind _ _ _ (step init x) rfl, ih]; rfl

theorem foldlM_skip {m : Type → Type} [Monad m] (hpure : ∀ {γ δ : Type} (a : γ) (k : γ → m δ), pure a >>= k = k a)
    (step : β → α → m β) (s : α) (hs : ∀ acc, step acc s = pure acc) (a b : List α) (init : β) :
    (a ++ s :: b).foldlM step init = (a ++ b).foldlM step init := by
  induction a generalizing init with
  | nil => rw [List.nil_append, List.nil_append, List.foldlM_cons, hs, hpure]
  | cons x a ih =>
    rw [List.cons_append, List.cons_append, List.foldlM_cons, List.foldlM_cons]
    exact congrArg _ (funext ih)

theorem prog_pure_bind {ε γ δ : Type} (a : γ) (k : γ → KayoProg σ τ ε δ) : pure a >>= k = k a := rfl

end KoreProofs
