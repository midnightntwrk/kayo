import KoreLean.Builtins.ScalarProof.Call

/-! Library collection profiles, kk:t34, t405 §(2), t453, t794.
    The sort attributes name operations. Their graph laws come from the
    declared symbol hooks at these profiles. A cell collection or a foreign
    element sort can require a different reading of t207. -/

namespace KoreLean.Builtin.Collections

def item : KSort := .app "SortKItem" []

inductive Kind where
  | list | set | map
  deriving DecidableEq, Repr

def Kind.tag : Kind → String
  | .list => "LIST"
  | .set => "SET"
  | .map => "MAP"

def Kind.hook : Kind → String
  | .list => "LIST.List"
  | .set => "SET.Set"
  | .map => "MAP.Map"

def Kind.args (k : Kind) : List KSort := if k = .map then [item, item] else [item]

structure Roles where
  sort : KSort
  unit : Head
  elem : Head
  concat : Head

def Named (sig : Signature) (h : Head) (args : List KSort) (out : KSort)
    (key : String) : Prop :=
  ∃ d, Declared sig d ⟨h, args, out⟩ ∧ hookName? d.attrs = some key

def named (sig : Signature) (h : Head) (args : List KSort) (out : KSort)
    (key : String) : Bool :=
  sig.sentences.any fun
    | .symbol d => d.name == h.name && decide (
      d.params = [] ∧ h.sorts = [] ∧ (⟨h, args, out⟩ : Operation) = d.operation [] ∧
      hookName? d.attrs = some key)
    | _ => false

def indexedNamed (sig : Signature) (h : Head) (args : List KSort) (out : KSort)
    (key : String) : Bool :=
  (sig.named h.name).any fun d => decide (
    d.params = [] ∧ h.sorts = [] ∧ (⟨h, args, out⟩ : Operation) = d.operation [] ∧
    hookName? d.attrs = some key)

@[csimp] theorem named_eq_indexed : @named = @indexedNamed := by
  funext sig h args out key
  unfold indexedNamed named
  rw [Signature.any_named, Signature.declarations]
  generalize sig.sentences = ss
  induction ss with
  | nil => rfl
  | cons s ss ih => cases s <;> simp only [List.any_cons, List.filterMap_cons, Bool.false_or, ih]

theorem named_sound {sig : Signature} {h : Head} {ts : List KSort} {s : KSort} {key : String}
    (yes : named sig h ts s key = true) : Named sig h ts s key := by
  unfold named at yes
  obtain ⟨sentence, source, ok⟩ := List.any_eq_true.mp yes
  cases sentence <;> try contradiction
  rename_i d
  have mem : d ∈ sig.declarations := List.mem_filterMap.mpr ⟨_, source, rfl⟩
  have ok := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨params, mono, op, attr⟩ := of_decide_eq_true ok
  refine ⟨d, ⟨mem, ?_, ?_, ?_⟩, attr⟩
  · change h.sorts.length = d.params.length
    simp only [mono, params, List.length_nil]
  · change h.sorts.all (sig.sortOK []) = true
    rw [mono] <;> rfl
  · change (⟨h, ts, s⟩ : Operation) = d.operation h.sorts
    rw [mono]
    exact op

def attributes? (sig : Signature) : KSort → Option Attrs
  | .app n [] => (sig.sorts[n]?).map SortDecl.attrs
  | _ => none

def reference? (attrs : Attrs) (name : String) : Option Head :=
  let read := fun p => if name == "unit" then (unitForm p).map (Head.mk · []) else
    match p with
    | .app ⟨n, []⟩ [.app h []] =>
      if n == name && (n != "element" || h.sorts.isEmpty) then some h else none
    | _ => none
  match attrs.filterMap read with
  | [h] => some h
  | _ => none

def element? (sig : Signature) (s : KSort) : Option Head := do
  reference? (← attributes? sig s) "element"

def libraryElement (sig : Signature) (k : Kind) (s : KSort) : Bool :=
  (element? sig s).any fun h => named sig h k.args s (k.tag ++ ".element")

/-- t794. Resolve writers by the hook and the full operation profile.
    NAMING prefers one hook attribute, breaking ties by symbol name. -/
def writer? (sig : Signature) (k : Kind) (s : KSort) (name : String) (args : List KSort) :
    Option Head :=
  let candidates := sig.declarations.filter fun d =>
    d.params.isEmpty && d.args == args && d.result == s &&
      hookName? d.attrs == some (k.tag ++ "." ++ name)
  let single := fun d : SymbolDecl => (Builtin.hookStrings d.attrs).length == 1
  let ordered := candidates.mergeSort fun a b =>
    if single a == single b then a.name ≤ b.name else single a
  ordered.head?.map fun d => ⟨d.name,[]⟩

/-- Use an explicit role for reading when available. The caller checks
    its hook and profile, including the element profile for cell sorts. -/
def resolveRole (sig : Signature) (k : Kind) (s : KSort) (attrs : Attrs)
    (name : String) (args : List KSort) : Option Head :=
  reference? attrs name <|> writer? sig k s name args

structure Known (sig : Signature) (k : Kind) (r : Roles) : Prop where
  domain : domainName? sig r.sort = some k.hook
  refs : ∃ attrs, attributes? sig r.sort = some attrs ∧
    resolveRole sig k r.sort attrs "unit" [] = some r.unit ∧
    reference? attrs "element" = some r.elem ∧
    resolveRole sig k r.sort attrs "concat" [r.sort,r.sort] = some r.concat
  empty : Named sig r.unit [] r.sort (k.tag ++ ".unit")
  singleton : ∃ args, Named sig r.elem args r.sort (k.tag ++ ".element")
  combine : Named sig r.concat [r.sort, r.sort] r.sort (k.tag ++ ".concat")
  separate : r.elem ≠ r.concat

def roles? (sig : Signature) (k : Kind) (s : KSort) : Option Roles := do
  guard (domainName? sig s == some k.hook)
  let attrs ← attributes? sig s
  let u ← resolveRole sig k s attrs "unit" []
  let e ← reference? attrs "element"
  let c ← resolveRole sig k s attrs "concat" [s,s]
  guard (e ≠ c)
  guard (named sig u [] s (k.tag ++ ".unit"))
  guard (named sig e k.args s (k.tag ++ ".element"))
  guard (named sig c [s,s] s (k.tag ++ ".concat"))
  return ⟨s, u, e, c⟩

open CheckedCall

theorem roles_sound {sig : Signature} {k : Kind} {s : KSort} {r : Roles}
    (ok : roles? sig k s = some r) : Known sig k r ∧ r.sort = s := by
  unfold roles? at ok
  obtain ⟨domain, rest⟩ := guard_some ok
  obtain ⟨attrs, ha, rest⟩ := bind_some rest
  obtain ⟨u, hu, rest⟩ := bind_some rest
  obtain ⟨e, he, rest⟩ := bind_some rest
  obtain ⟨c, hc, rest⟩ := bind_some rest
  obtain ⟨apart, rest⟩ := guard_some rest
  obtain ⟨unit, rest⟩ := guard_some rest
  obtain ⟨elem, rest⟩ := guard_some rest
  obtain ⟨concat, result⟩ := guard_some rest
  have eq : (⟨s, u, e, c⟩ : Roles) = r := Option.some.inj result
  subst r
  exact ⟨⟨eq_of_beq domain, ⟨attrs, ha, hu, he, hc⟩, named_sound unit, ⟨_, named_sound elem⟩,
    named_sound concat, apart⟩, rfl⟩

/-- The element of a library collection is declared at SortKItem. -/
theorem roles_item {sig : Signature} {k : Kind} {s : KSort} {r : Roles}
    (ok : roles? sig k s = some r) : Named sig r.elem k.args r.sort (k.tag ++ ".element") := by
  unfold roles? at ok
  obtain ⟨_, rest⟩ := guard_some ok
  obtain ⟨attrs, _, rest⟩ := bind_some rest
  obtain ⟨u, _, rest⟩ := bind_some rest
  obtain ⟨e, _, rest⟩ := bind_some rest
  obtain ⟨c, _, rest⟩ := bind_some rest
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨elem, rest⟩ := guard_some rest
  obtain ⟨_, result⟩ := guard_some rest
  have eq : (⟨s, u, e, c⟩ : Roles) = r := Option.some.inj result
  subst r
  exact named_sound elem

end KoreLean.Builtin.Collections
