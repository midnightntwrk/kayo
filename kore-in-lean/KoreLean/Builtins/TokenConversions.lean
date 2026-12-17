import KoreLean.Builtins.Substitution
import KoreLean.Builtins.Float

namespace KoreLean.Builtin.TokenConversions

open Collections (Named Value named_for)
open BinaryFloat

/-- t529 covers valid spellings only. t471 constrains the composite on
    named data without choosing a concrete float2string spelling. -/
structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  token : ∀ h s d, Named sig h [s] d "STRING.string2token" →
    domainName? sig s = some strings.hook → ∀ t,
    ((domainName? sig d = some booleans.hook ∧ (Scalar.bool? t).isSome = true) ∨
     (domainName? sig d = some Substitution.domain.hook ∧ Substitution.valid t = true)) →
    ∀ x, M.token s t x → ∀ z, M.rel h [x] z ↔ M.token d t z
  back : ∀ f g s d, Named sig f [s] d "STRING.float2string" →
    Named sig g [d] s "STRING.string2float" →
    domainName? sig s = some "FLOAT.Float" → domainName? sig d = some strings.hook →
    ∀ t x, Reads choice t x → Identified choice x →
    ∀ v, M.token s t v → ∀ z, (∃ u, M.rel f [v] u ∧ M.rel g [u] z) ↔ v = z

theorem Laws.absent {sig : Signature} {choice : Choice} {M : Model}
    (no : ∀ {h s d k}, Named sig h [s] d k → domainName? sig s = some strings.hook →
      k ∈ ["STRING.string2token","STRING.string2float"] → False) : Laws sig choice M :=
  ⟨fun _ _ _ h dom => False.elim (no h dom (by decide)),
   fun _ _ _ _ _ h _ dom => False.elim (no h dom (by decide))⟩

def host : Host := fun sig rs c =>
  match c.args, c.op.args with
  | [.dv s t], [_] =>
    if c.key = "STRING.string2token" ∧ domainName? sig s = some strings.hook ∧
        ((domainName? sig c.op.result = some booleans.hook ∧ (Scalar.bool? t).isSome = true) ∨
        (domainName? sig c.op.result = some Substitution.domain.hook ∧ Substitution.valid t = true)) then
      .value (.dv c.op.result t)
    else .unknown
  | [.app f [.dv s t]], [d] =>
    if c.key = "STRING.string2float" ∧ c.op.result = s ∧
        Collections.named sig f [s] d "STRING.float2string" = true ∧
        domainName? sig s = some "FLOAT.Float" ∧ domainName? sig d = some strings.hook ∧
        observesLiterals sig = true then
      match parse? rs t with
      | some x =>
        if identified rs x = true ∧ parse? rs (printFloat x) = some x then
          .value (.dv s (printFloat x))
        else .unknown
      | none => .unknown
    else .unknown
  | _, _ => .unknown

def plugin : Plugin := ⟨fun sig choice M => BinaryFloat.Laws sig choice M ∧ Laws sig choice M,host⟩

theorem plugin_sound : plugin.Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change BinaryFloat.Laws sig choice M ∧ Laws sig choice M at spec
  have checked := CheckedCall.of_call spec.1.index ok
  obtain ⟨r,_⟩ := spec.1.models
  change CorrectResult M ρ c (host sig rs c)
  unfold host
  split
  next s t _ args _ =>
    split
    next yes =>
      obtain ⟨key,dom,valid⟩ := yes
      have types := checked.unary args
      have good := List.all_eq_true.mp checked.operands s (by rw [types]; simp)
      obtain ⟨rt⟩ := r.texts _ good dom
      have value : Value M ρ (.dv s t) (rt.encode t) := (Scalar.Spells.text t).denotes rt ρ
      have token : M.token s t (rt.encode t) := by
        have e := (value _).mpr rfl
        rwa [Model.denotes,Model.denote,KSort.subst_id] at e
      have law := spec.2.token _ _ _ (named_for checked types rfl key) dom t valid _ token
      intro z
      rw [args, value.unary,law,Model.denotes,Model.denote,KSort.subst_id]
    next => exact True.intro
  next f s t d args types =>
    split
    next yes =>
      obtain ⟨key,out,inner,src,dst,obs⟩ := yes
      split
      next x parsed =>
        split
        next write =>
          have good : sig.sortOK [] s = true := out ▸ checked.output
          have read := parse_sound ext parsed
          have printed := parse_sound ext write.2
          have ident := identified_sound ext write.1
          obtain ⟨v,_,input⟩ := r.token s good src t x read
          obtain ⟨u,_,output⟩ := r.token s good src _ x printed
          have same := (r.identity obs s src read printed ident ident v u
            ((input v).mpr rfl) ((output u).mpr rfl)).mpr rfl
          subst u
          have law := spec.2.back _ _ _ _ (Collections.named_sound inner)
            (named_for checked types out key) src dst t x read ident v ((input v).mpr rfl)
          have token : Value M ρ (.dv s t) v := by
            intro z
            rw [Model.denotes,Model.denote,KSort.subst_id]
            exact input z
          have written : Value M ρ (.dv s (printFloat x)) v := by
            intro z
            rw [Model.denotes,Model.denote,KSort.subst_id]
            exact output z
          intro z
          rw [args,written z,← law,Model.denotes,Model.app_unary,Head.subst_id]
          exact exists_congr fun a => and_congr_left fun _ => token.unary f a
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.TokenConversions
