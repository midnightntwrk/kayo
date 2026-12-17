import KoreLean.Builtins.Guard
import KoreLean.Builtins.RangeMap
import KoreLean.Builtins.Float

/-! An unrecognized Bool spelling need not denote anything. For a strict
    context, evaluate the two possible inputs independently. If both yield
    the same answer, only the existence of the token remains in question. -/
namespace KoreLean.Builtin.BoolCases

structure Focus (sig : Signature) (α : Type) where
  s : KSort
  text : String
  fill : Bool → α
  good : sig.sortOK [] s = true
  dom : domainName? sig s = some booleans.hook

variable {sig : Signature} {M : Model} {ρ : Valuation M}

-- The leaf needs sortedness to restrict an unstated token to the Bool carrier.
def Leaf (p : Pat) (f : Focus sig Pat) : Prop :=
  ∀ {M : Model}, M.Sorted sig → ∀ (ρ : Valuation M) (r : Representation booleans M f.s) z,
    M.denotes ρ p z ↔ ∃ b, M.denotes ρ (.dv f.s f.text) (r.encode b) ∧ M.denotes ρ (f.fill b) z

def Tuple (ps : List Pat) (f : Focus sig (List Pat)) : Prop :=
  ∀ {M : Model}, M.Sorted sig → ∀ (ρ : Valuation M) (r : Representation booleans M f.s) xs,
    M.denoteArgs KSort.var ρ ps xs ↔
      ∃ b, M.denotes ρ (.dv f.s f.text) (r.encode b) ∧ M.denoteArgs KSort.var ρ (f.fill b) xs

def liftApp (h : Head) (f : Focus sig (List Pat)) : Focus sig Pat :=
  ⟨f.s,f.text,fun b => .app h (f.fill b),f.good,f.dom⟩

theorem liftApp_sound {ps : List Pat} {f : Focus sig (List Pat)} (h : Head)
    (exactArgs : Tuple ps f) : Leaf (.app h ps) (liftApp h f) := by
  intro M sorted ρ r z
  rw [Model.denotes,Model.denote]
  constructor
  · rintro ⟨xs,den,rel⟩
    obtain ⟨b,hb,v⟩ := (exactArgs sorted ρ r xs).mp den
    refine ⟨b,hb,?_⟩
    change M.denotes ρ (.app h (f.fill b)) z
    rw [Model.denotes,Model.denote]
    exact ⟨xs,v,rel⟩
  · rintro ⟨b,hb,v⟩
    change M.denotes ρ (.app h (f.fill b)) z at v
    rw [Model.denotes,Model.denote] at v
    obtain ⟨xs,den,rel⟩ := v
    exact ⟨xs,(exactArgs sorted ρ r xs).mpr ⟨b,hb,den⟩,rel⟩

mutual
  def focus (sig : Signature) (p : Pat) : Option {f : Focus sig Pat // Leaf p f} := do
    match hp : p with
    | .dv s t =>
      if ok : sig.sortOK [] s = true ∧ domainName? sig s = some booleans.hook ∧ Scalar.bool? t = none then
        return ⟨⟨s,t,fun b => .dv s (toString b),ok.1,ok.2.1⟩,by
          intro M sorted ρ r z
          rw [hp]
          constructor
          · intro v
            have val := v
            rw [Model.denotes,Model.denote,KSort.subst_id] at val
            obtain ⟨b,eq⟩ := (r.carrier z).mp (sorted.tokens s t ok.1 z val)
            exact ⟨b,eq.symm ▸ v,((Scalar.Spells.printBool b).denotes r ρ z).mpr eq⟩
          · rintro ⟨b,v,hb⟩
            exact ((Scalar.Spells.printBool b).denotes r ρ z).mp hb ▸ v⟩
      else none
    | .app h ps =>
      let f ← args sig ps
      return ⟨liftApp h f.val,by rw [hp]; exact liftApp_sound h f.property⟩
    | _ => none

  def args (sig : Signature) (ps : List Pat) : Option {f : Focus sig (List Pat) // Tuple ps f} := do
    match hs : ps with
    | [] => none
    | p :: rest =>
      match focus sig p with
      | some f =>
        return ⟨⟨f.val.s,f.val.text,fun b => f.val.fill b :: rest,f.val.good,f.val.dom⟩,by
          intro M sorted ρ r xs
          rw [hs,Model.denoteArgs]
          constructor
          · rintro ⟨y,ys,e,hy,hys⟩
            obtain ⟨b,v,den⟩ := (f.property sorted ρ r y).mp hy
            exact ⟨b,v,y,ys,e,den,hys⟩
          · rintro ⟨b,v,y,ys,e,den,hys⟩
            exact ⟨y,ys,e,(f.property sorted ρ r y).mpr ⟨b,v,den⟩,hys⟩⟩
      | none =>
        let f ← args sig rest
        return ⟨⟨f.val.s,f.val.text,fun b => p :: f.val.fill b,f.val.good,f.val.dom⟩,by
          intro M sorted ρ r xs
          rw [hs,Model.denoteArgs]
          constructor
          · rintro ⟨y,ys,e,hy,hys⟩
            obtain ⟨b,v,den⟩ := (f.property sorted ρ r ys).mp hys
            exact ⟨b,v,y,ys,e,hy,den⟩
          · rintro ⟨b,v,y,ys,e,hy,den⟩
            exact ⟨y,ys,e,hy,(f.property sorted ρ r ys).mpr ⟨b,v,den⟩⟩⟩
end

def evaluate (sig : Signature) (rs : Readings) (h : Head) (ps : List Pat) : Result :=
  match call? sig h ps with
  | some c => rangeMapHost sig rs c
  | none => .unknown

def Correct (M : Model) (ρ : Valuation M) (p : Pat) : Result → Prop
  | .value q => SameRegion (M.denotes ρ p) (M.denotes ρ q)
  | .undefined => ¬ Inhabits (M.denotes ρ p)
  | _ => True

theorem evaluate_sound {rs : Readings} {choice : Choice}
    (ext : ExtendsReadings choice rs) (sorted : M.Sorted sig)
    (spec : rangeMapPlugin.spec sig choice M) (typed : ρ.Sorted sig KSort.var)
    (h : Head) (ps : List Pat) :
    Correct M ρ (.app h ps) (evaluate sig rs h ps) := by
  unfold evaluate
  split
  next c ok =>
    have good := rangeMapPlugin_sound sig rs choice ext M sorted spec h ps c ok ρ typed
    obtain ⟨head,args,_⟩ := BinaryFloat.call_shape ok
    change CorrectResult M ρ c (rangeMapHost sig rs c) at good
    cases result : rangeMapHost sig rs c <;> rw [result] at good
    · rw [← head,← args]; exact good
    · exact True.intro
    · rw [← head,← args]; exact good
    · exact True.intro
  next => exact True.intro

/-- t423. Rewriting a rule image alone does not resolve silence at
    another occurrence of the hook in an equation premise. Leave the
    choice to the equation reader when it tests this hook's definedness. -/
def premise (sig : Signature) (h : Head) : Bool :=
  sig.axioms.any fun f => match f.body with
    | .bin .imp _ condition _ => !condition.every fun
      | .test .ceil _ _ p => p.every fun
        | .app k _ => k != h
        | _ => true
      | _ => true
    | _ => false

def run (sig : Signature) (rs : Readings) (c : Call) : Result :=
  if c.key.startsWith "RANGEMAP." then
    match args sig c.args with
    | some f =>
      let branch := fun b => evaluate sig rs c.op.head (f.val.fill b)
      match branch false, branch true with
      | .undefined,.undefined => .undefined
      | .value p,.value q =>
        if p = q ∧ sig.result? p = some c.op.result ∧ p.every (P1.nodeOK sig []) = true ∧
            Guard.writtenResult sig c = true ∧ premise sig c.op.head = false then
          .value (Guard.guarded c.op.result p f.val.s (.dv f.val.s f.val.text))
        else .unknown
      | _,_ => .unknown
    | none => .unknown
  else .unknown

def plugin : Plugin :=
  ⟨fun sig choice M => ScalarLaws sig M ∧ rangeMapPlugin.spec sig choice M,run⟩

theorem plugin_sound : plugin.Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change ScalarLaws sig M ∧ rangeMapPlugin.spec sig choice M at spec
  change CorrectResult M ρ c (run sig rs c)
  unfold run
  split
  next =>
    split
    next f _ =>
      obtain ⟨r⟩ := spec.1.bools f.val.s f.val.good f.val.dom
      have casesAt := liftApp_sound c.op.head f.property sorted ρ r
      have left := evaluate_sound ext sorted spec.2 typed c.op.head (f.val.fill false)
      have right := evaluate_sound ext sorted spec.2 typed c.op.head (f.val.fill true)
      dsimp only
      split
      next a b =>
        rw [a] at left
        rw [b] at right
        rintro ⟨z,hz⟩
        obtain ⟨v,_,value⟩ := (casesAt z).mp hz
        cases v
        · exact left ⟨z,value⟩
        · exact right ⟨z,value⟩
      next p q a b =>
        split
        next yes =>
          obtain ⟨rfl,out,kids,_⟩ := yes
          rw [a] at left
          rw [b] at right
          have tp := sorted.of_every _ _ kids out ρ typed
          intro z
          rw [Guard.guarded_iff tp,casesAt]
          constructor
          · rintro ⟨v,den,val⟩
            refine ⟨?_,_,den⟩
            cases v
            · exact (left z).mp val
            · exact (right z).mp val
          · rintro ⟨val,y,den⟩
            have token := den
            rw [Model.denotes,Model.denote,KSort.subst_id] at token
            obtain ⟨v,rfl⟩ := (r.carrier y).mp (sorted.tokens _ _ f.val.good y token)
            refine ⟨v,den,?_⟩
            cases v
            · exact (left z).mpr val
            · exact (right z).mpr val
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.BoolCases
