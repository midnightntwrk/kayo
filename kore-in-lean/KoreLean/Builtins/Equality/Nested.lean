import KoreLean.Builtins.ScalarProof.Call
import KoreLean.Builtins.Equality.Deep
import KoreLean.Builtins.Collections.Sequence
import KoreLean.Builtins.Collections.More
import KoreLean.Builtins.Collections.Meet

namespace KoreLean.Builtin.Equality

open Collections (item)

private def runCached (roles : Resolver) (u : Collections.Runtime) (k : Collections.Kind)
    (c : Call) : Result :=
  if c.key = "LIST.sizeMInt" ∨ c.key = k.sizeKey ∨ c.key = k.memberKey ∨
      c.key = "LIST.get" ∨ c.key = "MAP.lookup" then u.run k c
  else u.normalizeUsing roles.val k c

private theorem runCached_eq (roles : Resolver) :
    runCached roles = Collections.Runtime.run := by
  funext u k c
  unfold runCached
  split
  · rfl
  next no =>
    simp only [not_or] at no
    simp only [Collections.Runtime.run,no.1,no.2.1,no.2.2.1,no.2.2.2.1,no.2.2.2.2,
      ite_false,roles.property,Collections.Runtime.normalize]

private def cachedHost (roles : Resolver) (reader : Collections.Reader) : Host := fun sig rs c =>
  let run := fun k => runCached roles
    ⟨sig,rs,reader.accept sig rs,reader.compare sig rs,reader.index sig rs⟩ k c
  if c.key.startsWith "LIST." then run .list
  else if c.key.startsWith "SET." then run .set
  else if c.key.startsWith "MAP." then run .map
  else .unknown

private theorem cachedHost_eq (roles : Resolver) : cachedHost roles = Collections.host := by
  funext reader sig rs c
  simp only [cachedHost,runCached_eq]
  rfl

private def isSingleton : Result → Bool
  | .singleton _ => true
  | _ => false

/-- The ordinary item reader suffices for flat collections. At each further
    depth a singleton reply from the previous collection reader can also
    establish a value, e.g. for a map stored as an item in a second map. -/
def nestedAtom (u : Runtime) (inner : Collections.Reader) (h : Head) (ps : List Pat) : Bool :=
  (call? u.sig h ps).any fun c => isSingleton (cachedHost u.cache.roles inner u.sig u.rs c)

private def singletonRun (roles : Resolver) (u : Collections.Runtime) (k : Collections.Kind)
    (c : Call) : Bool :=
  if c.key = "LIST.sizeMInt" ∨ c.key = k.sizeKey ∨ c.key = k.memberKey ∨
      c.key = "LIST.get" ∨ c.key = "MAP.lookup" then isSingleton (u.run k c)
  else
    match roles.val u.sig k c.op.result with
    | none => false
    | some r =>
      match Collections.read k r u.accept (.app c.op.head c.args) with
      | none => false
      | some xs => u.checkKeys k xs == some true

private theorem singletonRun_eq (roles : Resolver) (u : Collections.Runtime)
    (k : Collections.Kind) (c : Call) :
    singletonRun roles u k c = isSingleton (runCached roles u k c) := by
  unfold singletonRun runCached Collections.Runtime.normalizeUsing
  split
  · rfl
  cases roles.val u.sig k c.op.result with
  | none => rfl
  | some r =>
    simp only
    cases Collections.read k r u.accept (.app c.op.head c.args) with
    | none => rfl
    | some xs =>
      simp only
      rcases u.checkKeys k xs with _ | (_ | _) <;> rfl

private def singletonAtom (u : Runtime) (inner : Collections.Reader) (h : Head) (ps : List Pat) :=
  (call? u.sig h ps).any fun c =>
    let run := fun k => singletonRun u.cache.roles
      ⟨u.sig,u.rs,inner.accept u.sig u.rs,inner.compare u.sig u.rs,inner.index u.sig u.rs⟩ k c
    if c.key.startsWith "LIST." then run .list
    else if c.key.startsWith "SET." then run .set
    else if c.key.startsWith "MAP." then run .map
    else false

@[csimp] private theorem nestedAtom_eq : nestedAtom = singletonAtom := by
  funext u inner h ps
  unfold nestedAtom singletonAtom
  congr 1
  funext c
  simp only [cachedHost,singletonRun_eq]
  split
  · rfl
  split
  · rfl
  split <;> rfl

def nestedReader (cache : Cache) : Nat → Collections.Reader
  | 0 => reader cache
  | n + 1 =>
    let inner := nestedReader cache n
    { accept := fun sig rs p =>
        let u : Runtime := ⟨sig,rs,cache⟩
        sig.result? p == some item && p.every (P1.nodeOK sig []) &&
          Deep.singleWith u (nestedAtom u inner) p
      compare := fun sig rs => Deep.compare ⟨sig,rs,cache⟩
      index := fun sig rs => Deep.index ⟨sig,rs,cache⟩
      spec := fun sig c M => Laws cache sig c M ∧ Collections.Laws sig c M ∧ M.InjectionLaws sig }

theorem nestedSpec (cache : Cache) (n : Nat) {sig : Signature} {c : Choice} {M : Model}
    (h : Laws cache sig c M ∧ Collections.Laws sig c M ∧ M.InjectionLaws sig) :
    (nestedReader cache n).spec sig c M := by
  cases n with
  | zero => exact h.1
  | succ => exact h

theorem nestedAtom_sound {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
    (f : Deep.Facts u choice M ρ) (n : Nat) (ih : (nestedReader u.cache n).Sound) :
     ∀ h ps, nestedAtom u (nestedReader u.cache n) h ps = true →
    ∃ x, Collections.Value M ρ (.app h ps) x := by
  intro h ps ok
  unfold nestedAtom at ok
  rw [cachedHost_eq] at ok
  cases ask : call? u.sig h ps with
  | none => simp [ask] at ok
  | some c =>
    simp only [ask,Option.any_some,isSingleton] at ok
    have sound := Collections.plugin_sound ih u.sig u.rs choice f.basis.selected M f.basis.sorted
      ⟨f.library,nestedSpec u.cache n ⟨f.basis.laws,f.library,f.casts⟩⟩ h ps c ask ρ f.basis.typed
    obtain ⟨head,args⟩ := CheckedCall.call_head_args ask
    change CorrectResult M ρ c (Collections.host (nestedReader u.cache n) u.sig u.rs c) at sound
    split at ok <;> try contradiction
    next _ hit =>
      rw [hit] at sound
      obtain ⟨_, x, value⟩ := sound
      rw [head,args] at value
      exact ⟨x,fun z => (value z).trans eq_comm⟩

theorem nestedSound (cache : Cache) (n : Nat) : (nestedReader cache n).Sound := by
  induction n with
  | zero => exact reader_sound cache
  | succ n ih =>
    intro sig rs choice ext M sorted laws ρ typed
    change Laws cache sig choice M ∧ Collections.Laws sig choice M ∧ M.InjectionLaws sig at laws
    let u : Runtime := ⟨sig,rs,cache⟩
    let inner := nestedReader cache n
    obtain ⟨atoms⟩ := reader_sound cache sig rs choice ext M sorted laws.1 ρ typed
    have f : Deep.Facts u choice M ρ := ⟨⟨⟨ext, laws.1, sorted, typed⟩, laws.2.1, atoms⟩, laws.2.2⟩
    have extra := nestedAtom_sound f n ih
    let accept := fun p => sig.result? p == some item && p.every (P1.nodeOK sig []) &&
      Deep.singleWith u (nestedAtom u inner) p
    have total : ∀ p, ∃ x, accept p = true → Collections.IsItem ρ p x := by
      intro p
      by_cases ok : accept p = true
      · simp only [accept,Bool.and_eq_true,beq_iff_eq] at ok
        obtain ⟨x, val⟩ := Deep.valueWith f.toValues extra ok.1.2 ok.2
        exact ⟨x, fun _ => ⟨sorted.of_every p item ok.1.2 ok.1.1 ρ typed x ((val _).mpr rfl), val⟩⟩
      · exact ⟨ρ.elem ⟨"_",item,false⟩,fun h => False.elim (ok h)⟩
    let v := fun p => Classical.choose (total p)
    have val : ∀ p, accept p = true → Collections.IsItem ρ p (v p) :=
      fun p => Classical.choose_spec (total p)
    change Nonempty (Collections.Items M ρ accept (Deep.compare u))
    refine ⟨⟨v,fun p h => (val p h).1,fun p h => (val p h).2,?_⟩⟩
    intro p q hp hq result check
    have vp := (val p hp).2
    have vq := (val q hq).2
    simp only [accept,Bool.and_eq_true,beq_iff_eq] at hp hq
    exact Deep.compare_typed f hp.1.1 hq.1.1 hp.1.2 hq.1.2 check vp vq

def nestedTest (u : Runtime) (p : Pat) : Bool :=
  u.sig.result? p == some kSort && p.every (P1.nodeOK u.sig []) &&
    Deep.singleWith u (nestedAtom u (nestedReader u.cache 4)) p

def nestedEquality (cache : Cache) : Plugin :=
  ⟨(Deep.plugin cache).spec, fun sig rs c =>
    let u : Runtime := ⟨sig,rs,cache⟩
    if c.key = name false then Deep.equalUsing u (nestedTest u) false c
    else if c.key = name true then Deep.equalUsing u (nestedTest u) true c
    else if c.key = "KEQUAL.ite" then
      Runtime.branchWith (Deep.singleWith u (nestedAtom u (nestedReader cache 4))) u c
    else .unknown⟩

theorem nestedEquality_sound (cache : Cache) : (nestedEquality cache).Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change (Laws cache sig choice M ∧ Operations sig M) ∧
    Collections.Laws sig choice M ∧ M.InjectionLaws sig at laws
  let u : Runtime := ⟨sig, rs, cache⟩
  obtain ⟨atoms⟩ := reader_sound cache sig rs choice ext M sorted laws.1.1 ρ typed
  have f : Deep.Facts u choice M ρ := ⟨⟨⟨ext, laws.1.1, sorted, typed⟩, laws.2.1, atoms⟩, laws.2.2⟩
  have checked := CheckedCall.of_call laws.1.1.scalar.index ok
  have single : ∀ p, nestedTest u p = true → u.sig.result? p = some kSort ∧
      p.every (P1.nodeOK u.sig []) = true ∧ ∃ x, M.carrier kSort x ∧ Collections.Value M ρ p x := by
    intro p good
    simp only [nestedTest,Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨x, val⟩ := Deep.valueWith f.toValues (nestedAtom_sound f 4 (nestedSound cache 4))
      good.1.2 good.2
    exact ⟨good.1.1,good.1.2,x,sorted.of_every p kSort good.1.2 good.1.1 ρ typed x ((val _).mpr rfl),val⟩
  simp only [nestedEquality]
  split
  next key => exact Deep.equalUsing_correct (negated := false) single f laws.1.2 checked key
  split
  next key => exact Deep.equalUsing_correct (negated := true) single f laws.1.2 checked key
  split
  next key =>
    refine Runtime.branchWith_correct ?_ f.basis laws.1.2 checked key
    intro p typed live
    obtain ⟨x,hx⟩ := Deep.valueWith f.toValues (nestedAtom_sound f 4 (nestedSound cache 4))
      typed live
    exact ⟨x,(hx x).mpr rfl⟩
  · exact True.intro

def nestedPlugin (cache : Cache) : Plugin :=
  let r := nestedReader cache 4
  (nestedEquality cache).combine <|
    ({ Collections.plugin r with host := cachedHost cache.roles r }).combine <| (Collections.More.plugin r).combine <|
      (Collections.Sequence.plugin r).combine (Collections.Meet.plugin r)

theorem nestedPlugin_sound (cache : Cache) : (nestedPlugin cache).Sound := by
  unfold nestedPlugin
  rw [cachedHost_eq]
  let sound := nestedSound cache 4
  exact Plugin.combine_sound (nestedEquality_sound _) <|
    Plugin.combine_sound (Collections.plugin_sound sound)
      (Plugin.combine_sound (Collections.More.plugin_sound sound)
        (Plugin.combine_sound (Collections.Sequence.plugin_sound sound) (Collections.Meet.plugin_sound sound)))

end KoreLean.Builtin.Equality
