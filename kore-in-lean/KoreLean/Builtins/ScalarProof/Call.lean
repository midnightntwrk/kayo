import KoreLean.Builtins.Interface

/-! The plugin contract only permits calls admitted by the signature.
    Extract the instantiated declaration and the checked operand sorts once. -/

namespace KoreLean.Builtin

structure CheckedCall (sig : Signature) (c : Call) : Prop where
  symbol : ∃ d, Declared sig d c.op ∧ hookName? d.attrs = some c.key
  operands : c.op.args.all (sig.sortOK []) = true
  output : sig.sortOK [] c.op.result = true
  profile : c.args.map sig.result? = c.op.args.map some

namespace CheckedCall

variable {sig : Signature} {c : Call}

theorem bind_some {α β : Type} {a : Option α} {f : α → Option β} {b : β}
    (ok : (a >>= f) = some b) : ∃ x, a = some x ∧ f x = some b :=
  Option.bind_eq_some_iff.mp ok

theorem guard_some {α : Type} {p : Prop} [Decidable p]
    {f : Unit → Option α} {a : α} (ok : (guard p >>= f) = some a) :
    p ∧ f () = some a := by
  unfold guard at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · change (none : Option α) = some a at ok
    cases ok

/-- An actual call uses the original argument list in order. The check on
    the result sort is separate from the model law for the returned value. -/
theorem call_head_args {h : Head} {ps : List Pat}
    (ok : Builtin.call? sig h ps = some c) : c.op.head = h ∧ c.args = ps := by
  unfold Builtin.call? at ok
  obtain ⟨d, _, rest⟩ := bind_some ok
  obtain ⟨key, _, rest⟩ := bind_some rest
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨⟨ts, out⟩, _, rest⟩ := bind_some rest
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨_, result⟩ := guard_some rest
  have eq : (⟨key, ⟨h, ts, out⟩, ps⟩ : Builtin.Call) = c := Option.some.inj result
  subst c
  exact ⟨rfl, rfl⟩

private theorem subst_map (σ : SortEnv) (ts : List KSort) :
    KSort.substList σ ts = ts.map (KSort.subst σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [KSort.substList, ih, List.map_cons]

private theorem instance_of_profile (index : HookIndex sig)
    {d : SymbolDecl} {h : Head} {ts : List KSort} {out : KSort}
    (hd : sig.symbols[h.name]? = some d) (hook : hookSource sig h.name d = true)
    (prof : sig.profile? h = some (ts, out))
    (ground : h.sorts.all (sig.sortOK []) = true) : Declared sig d ⟨h, ts, out⟩ := by
  have origin : d ∈ sig.declarations ∧ d.name = h.name := by
    simp only [hookSource, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hook
    exact hook.elim (index _ _ hd) (fun pair => ⟨pair.2, pair.1⟩)
  obtain ⟨mem, name⟩ := origin
  unfold Signature.profile? at prof
  obtain ⟨d', hd', ok⟩ := bind_some prof
  have eq := Option.some.inj (hd'.symm.trans hd)
  subst d'
  obtain ⟨arity, pair⟩ := guard_some ok
  have pairEq : (KSort.substList (KSort.inst d.params h.sorts) d.args,
      d.result.subst (KSort.inst d.params h.sorts)) = (ts, out) :=
    Option.some.inj pair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pairEq
  refine ⟨mem, (eq_of_beq arity).symm, ground, ?_⟩
  unfold SymbolDecl.operation
  cases h
  simp only [subst_map, name]

theorem of_call (index : HookIndex sig) {h : Head} {ps : List Pat}
    (ok : call? sig h ps = some c) : CheckedCall sig c := by
  unfold call? at ok
  obtain ⟨d, hd, rest⟩ := bind_some ok
  obtain ⟨key, hk, rest⟩ := bind_some rest
  obtain ⟨hook, rest⟩ := guard_some rest
  obtain ⟨⟨ts, out⟩, prof, rest⟩ := bind_some rest
  obtain ⟨sorted, rest⟩ := guard_some rest
  obtain ⟨args, result⟩ := guard_some rest
  have eq : (⟨key, ⟨h, ts, out⟩, ps⟩ : Call) = c := Option.some.inj result
  subst c
  obtain ⟨heads, outOK⟩ := Bool.and_eq_true_iff.mp sorted
  obtain ⟨ground, argsOK⟩ := Bool.and_eq_true_iff.mp heads
  exact ⟨⟨d, instance_of_profile index hd hook prof ground, hk⟩,
    argsOK, outOK, eq_of_beq args⟩

private theorem map_some_inj {ss ts : List KSort} (h : ss.map some = ts.map some) :
    ss = ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp_all
  | cons s ss ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih h.2]

theorem binary (checked : CheckedCall sig c) {s t : KSort} {a b : String}
    (args : c.args = [.dv s a, .dv t b]) :
    c.op.args = [s,t] ∧ sig.sortOK [] s = true ∧ sig.sortOK [] t = true := by
  have eq := checked.profile.symm
  rw [args] at eq
  have types : c.op.args = [s,t] := map_some_inj (ts := [s,t]) eq
  refine ⟨types, ?_⟩
  have ok := checked.operands
  rw [types] at ok
  exact ⟨(Bool.and_eq_true_iff.mp ok).1,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1⟩

theorem unary (checked : CheckedCall sig c) {s : KSort} {a : String}
    (args : c.args = [.dv s a]) : c.op.args = [s] := by
  have eq := checked.profile.symm
  rw [args] at eq
  exact map_some_inj (ts := [s]) eq

end CheckedCall
end KoreLean.Builtin
