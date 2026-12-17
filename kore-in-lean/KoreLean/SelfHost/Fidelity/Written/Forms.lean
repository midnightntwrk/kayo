import KoreLean.SelfHost.Fidelity.Written.Reader
import KoreLean.Proofs.Parser.Forms

namespace KoreLean.SelfHost.Written.Fidelity

theorem Good.literal (s : String) : Good (.lit s) := rfl

theorem Good.var (x : Var) : Good (.var x) := by
  change part (inj (if x.isSet then "KoreSetVar" else "KoreElemVar")
    "KorePattern" (variableTerm x)) = _
  rw [part_inj, part_variable]
  obtain ⟨_,_,set⟩ := x
  cases set <;> rfl

theorem Good.application (h : Head) (ordinary : Parser.logicalNames.contains h.name = false)
    (ps : List Pat) (args : ∀ p ∈ ps, Good p) : Good (.app h ps) := by
  rw [Good, Written.application h ordinary, part_inj, part_app h ps args] <;> rfl

theorem Good.domain (s : KSort) (v : String) : Good (.dv s v) := by
  rw [Good, Written.domain, part_node]
  simp only [List.map_cons, List.map_nil, part_sort, part_token]
  rfl

private theorem unary (op : Unary) (s : KSort) (p : Pat) (h : Good p) :
    Good (.un op s p) := by
  unfold Good at h
  change part (node (if op == .neg then "Not" else "Next") [sort s, Written.pattern p]) = _
  simp only [part_node, List.map_cons, List.map_nil, part_sort, h]
  cases op <;> rfl

private theorem binary (op : Binary) (s : KSort) (p q : Pat)
    (allowed : op ≠ .conj ∧ op ≠ .disj) (a : Good p) (b : Good q) :
    Good (.bin op s p q) := by
  unfold Good at a b
  change part (SelfHost.binary op s [Written.pattern p, Written.pattern q]) = _
  cases op with
  | conj => exact False.elim (allowed.1 rfl)
  | disj => exact False.elim (allowed.2 rfl)
  | _ =>
    simp only [SelfHost.binary, part_node, List.map_cons, List.map_nil, part_sort, a, b]
    rfl

private theorem test (op : TestOp) (a s : KSort) (p : Pat) (h : Good p) :
    Good (.test op a s p) := by
  unfold Good at h
  change part (node (if op == .ceil then "Ceil" else "Floor")
    [sort a, sort s, Written.pattern p]) = _
  simp only [part_node, List.map_cons, List.map_nil, part_sort, h]
  cases op <;> rfl

private theorem comparison (op : CompareOp) (a s : KSort) (p q : Pat)
    (hp : Good p) (hq : Good q) : Good (.cmp op a s p q) := by
  unfold Good at hp hq
  change part (node (if op == .eq then "Equals" else "In")
    [sort a, sort s, Written.pattern p, Written.pattern q]) = _
  simp only [part_node, List.map_cons, List.map_nil, part_sort, hp, hq]
  cases op <;> rfl

private theorem binding (op : Binder) (s : KSort) (x : Var) (p : Pat)
    (kind : x.isSet = op.fixed) (fixed : op.fixed = true → x.ty = s) (h : Good p) :
    Good (.bind op s x p) := by
  unfold Good at h
  change part (binder op s x [Written.pattern p]) = _
  obtain ⟨n,t,set⟩ := x
  cases op <;> cases set <;> simp [Binder.fixed] at kind fixed
  all_goals
    try subst t
    simp only [binder, part_node, List.map_cons, List.map_nil, part_sort, part_variable, h]
    rfl

private theorem returned {p q : Pat} {ts rest : List Parser.Token} (ok : Good p)
    (hit : (pure p : Parser.P Pat).run ts = .ok (q, rest)) : Good q := by
  have eq : p = q := (Prod.mk.inj (Except.ok.inj hit)).1
  exact eq ▸ ok

/-- For the common productions use the ordinary grammar inversion
    lemma. The original callback result remains available so the four
    retained productions can use their own output even at arity one. -/
private theorem ordinary {n : String} {ss : List KSort} {ps : List Pat} {p : Pat}
    {ts rest : List Parser.Token} (args : ∀ q ∈ ps, Good q)
    (written : (Parser.Verbatim.build n ss ps).run ts = .ok (p, rest))
    (f : Parser.Form n ss ps p) : Good p := by
  cases f with
  | symbol _ _ _ head => exact .application ⟨n,ss⟩ head ps args
  | top _ | bot _ =>
    simp only [Good, Written.pattern, Pat.fold, Written.encodeNode, SelfHost.encodeNode, part_node,
      List.map_cons, List.map_nil, part_sort]
    rfl
  | dv s v => exact .domain s v
  | neg s p | next s p => exact unary _ s p (args _ (.head _))
  | conj s ps => exact returned (variadic_and s ps args) written
  | disj s ps => exact returned (variadic_or s ps args) written
  | imp s p q =>
    exact binary .imp s p q (by decide) (args p (.head _)) (args q (.tail _ (.head _)))
  | iff s p q =>
    exact binary .iff s p q (by decide) (args p (.head _)) (args q (.tail _ (.head _)))
  | rewrites s p q =>
    exact binary .rewrites s p q (by decide) (args p (.head _)) (args q (.tail _ (.head _)))
  | ex s x p kind =>
    exact binding .ex s x p kind (by intro h; contradiction) (args p (.tail _ (.head _)))
  | all s x p kind =>
    exact binding .all s x p kind (by intro h; contradiction) (args p (.tail _ (.head _)))
  | mu x p kind =>
    exact binding .mu x.ty x p kind (fun _ => rfl) (args p (.tail _ (.head _)))
  | nu x p kind =>
    exact binding .nu x.ty x p kind (fun _ => rfl) (args p (.tail _ (.head _)))
  | ceil a s p | floor a s p => exact test _ a s p (args p (.head _))
  | eq a s p q | mem a s p q =>
    exact comparison _ a s p q (args p (.head _)) (args q (.tail _ (.head _)))
  | left _ _ _ => exact returned (associated true _ (args _ (.head _))) written
  | right _ _ _ => exact returned (associated false _ (args _ (.head _))) written

theorem built {n : String} {ss : List KSort} {ps : List Pat} {p : Pat}
    {ts rest : List Parser.Token} (args : ∀ q ∈ ps, Good q)
    (hit : (Parser.Verbatim.build n ss ps).run ts = .ok (p, rest)) : Good p := by
  have written := hit
  unfold Parser.Verbatim.build at hit
  split at hit <;> subst_vars
  · exact returned (variadic_and _ _ args) hit
  · exact returned (variadic_or _ _ args) hit
  · unfold Parser.Surface.retain at hit
    split at hit <;> subst_vars
    · exact returned (associated true _ (args _ (.head _))) hit
    · exact returned (associated false _ (args _ (.head _))) hit
    · exact ordinary args written (Parser.application_sound hit).1

end KoreLean.SelfHost.Written.Fidelity
