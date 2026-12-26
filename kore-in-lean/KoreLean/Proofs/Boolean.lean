import KoreLean.Proofs.Primitive.Structural
import KoreLean.Proofs.Mixed.Conditional
import KoreLean.Proofs.Structural.Deployed
import KoreLean.Proofs.Boolean.Runtime
import KoreLean.Proofs.Mixed
import KoreLean.Proofs.Packet
import KoreLean.Proofs.Generated.TokenDecision
import KoreLean.Proofs.Results

namespace KoreLean.BooleanModel

variable {sig : Signature} {c : Choice} {R : Steps} {ps : Registry.Table}
  {x : Request} {answer : Bool}

/-- Fixing a completion of unresolved priorities here exhibits a model.
    It does not constrain priority in the all-models P2 statement. -/
def baseWith (D : Dispatch) (std : Standard) (sig : Signature) (c : Choice) : Frame :=
  ⟨std,sig,c,algebraWith D sig (fun _ _ _ => False),fun _ => 50⟩

def base (std : Standard) (sig : Signature) (c : Choice) : Frame :=
  baseWith .standard std sig c

/-- Clients with equations can prove precisely the surviving assertions.
    EquationOrder.of_satisfies also accepts a proof of the unrestricted
    formula when no priority analysis is needed. -/
theorem Declarations.textModelWith (a : Declarations sig) (D : Dispatch)
    (priority : Choice → Formula → Option Nat) (unresolved : Formula → Nat)
    (holds : ∀ f ∈ sig.axioms, asserted f = true → CellErratum.kept sig f = true →
      EquationOrder.Holds sig c (EquationOrder.rank (priority c) unresolved c) (algebraWith D sig R) f) :
    ModelsText (Backend.runtime.registryStandard ps priority) sig c unresolved (algebraWith D sig R) where
  sorted := sortedWith
  attributes := a.attributesWith c
  sentences := holds
  aliases := fun d l r mem => False.elim (a.noAlias d l r mem)
  injections := a.injections _
  units := a.primitive.units
  builtin := a.runtimeWith
  extra := True.intro

theorem Declarations.realizesWith (a : Declarations x.signature) (D : Dispatch)
    (priority : Choice → Formula → Option Nat)
    (static : GeneratedModel.staticRules x.signature = true)
    (assign : ExtendsReadings c x.readings) (allow : Registry.Admissible ps c)
    (holds : ∀ f ∈ x.signature.axioms, asserted f = true → CellErratum.kept x.signature f = true →
      EquationOrder.Holds x.signature c (EquationOrder.rank (priority c) (fun _ => 50) c)
        (algebraWith D x.signature (baseWith D (Backend.runtime.registryStandard ps priority) x.signature c).Transition) f) :
    let std := Backend.runtime.registryStandard ps priority
    (baseWith D std x.signature c).maximal.Realizes std x := by
  let w := baseWith D (Backend.runtime.registryStandard ps priority) x.signature c
  have rules := (GeneratedModel.static_iff (w := w)).mp static
  exact ⟨rfl,rfl,assign,Frame.maximal_lawful rules allow
    (a.textModelWith (ps := ps) (c := c) (R := w.Transition) D priority w.unstated holds)⟩

theorem Declarations.textModel (a : Declarations sig)
    (priority : Choice → Formula → Option Nat) (unresolved : Formula → Nat)
    (holds : ∀ f ∈ sig.axioms, asserted f = true → CellErratum.kept sig f = true →
      EquationOrder.Holds sig c (EquationOrder.rank (priority c) unresolved c) (algebra sig R) f) :
    ModelsText (Backend.runtime.registryStandard ps priority) sig c unresolved (algebra sig R) :=
  a.textModelWith (ps := ps) (R := R) (c := c) .standard priority unresolved holds

theorem Declarations.realizes (a : Declarations x.signature)
    (priority : Choice → Formula → Option Nat)
    (static : GeneratedModel.staticRules x.signature = true)
    (assign : ExtendsReadings c x.readings) (allow : Registry.Admissible ps c)
    (holds : ∀ f ∈ x.signature.axioms, asserted f = true → CellErratum.kept x.signature f = true →
      EquationOrder.Holds x.signature c (EquationOrder.rank (priority c) (fun _ => 50) c)
        (algebra x.signature (base (Backend.runtime.registryStandard ps priority) x.signature c).Transition) f) :
    let std := Backend.runtime.registryStandard ps priority
    (base std x.signature c).maximal.Realizes std x :=
  a.realizesWith (x := x) .standard priority static assign allow holds

theorem Ready.runtime (a : Ready sig) : Backend.runtime.hooks sig c (algebra sig R) :=
  a.toDeclarations.runtime

theorem Ready.textModel (a : Ready sig) (priority : Choice → Formula → Option Nat)
    (unresolved : Formula → Nat) :
    ModelsText (Backend.runtime.registryStandard ps priority) sig c unresolved (algebra sig R) := by
  refine a.toDeclarations.textModel (ps := ps) (R := R) (c := c) priority unresolved ?_
  intro f mem mark
  rw [(a.axiomOK mem).1] at mark
  contradiction

def supports (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ shape x.signature = true ∧
    GeneratedModel.staticRules x.signature = true)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

theorem supported (ok : supports x = true) :
    P1.Answerable x ∧ Ready x.signature ∧ GeneratedModel.staticRules x.signature = true := by
  unfold supports at ok
  obtain ⟨pass,shapeOK,static⟩ := of_decide_eq_true ok
  have valid := (P1.refusal_none x).mp pass
  exact ⟨valid,Ready.of_shape shapeOK ⟨_,valid.1.requestPresents x⟩,static⟩

/-- The maximal interpretation of static rewrite rules has the very
    same Boolean literal and head graphs as the empty-step algebra. -/
theorem realizes (priority : Choice → Formula → Option Nat) (ok : supports x = true)
    (assign : ExtendsReadings c x.readings) (allow : Registry.Admissible ps c) :
    let std := Backend.runtime.registryStandard ps priority
    (base std x.signature c).maximal.Realizes std x := by
  let std := Backend.runtime.registryStandard ps priority
  let w := base std x.signature c
  obtain ⟨_,a,static⟩ := supported ok
  have rules := (GeneratedModel.static_iff (w := w)).mp static
  exact ⟨rfl,rfl,assign,Frame.maximal_lawful rules allow
    (a.textModel (ps := ps) (c := c) (R := w.Transition) priority w.unstated)⟩

theorem p3_iff (priority : Choice → Formula → Option Nat) (ok : supports x = true) :
    Registry.satisfiable ps x.readings = true ↔
      P3 (Backend.runtime.registryStandard ps priority) x := by
  rw [Registry.satisfiable_iff]
  constructor
  · rintro ⟨c,assign,allow⟩
    exact Frame.hasModel (realizes priority ok assign allow)
  · rintro ⟨_,c,_,assign,lawful⟩
    exact ⟨c,assign,lawful.readings⟩

theorem model?_sound (priority : Choice → Formula → Option Nat)
    (observed : model? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (Backend.runtime.registryStandard ps priority) x) := by
  unfold model? at observed
  split at observed
  next ok =>
    rw [← Option.some.inj observed]
    exact ⟨(supported ok).1,p3_iff priority ok⟩
  next => contradiction

end KoreLean.BooleanModel

namespace KoreLean.Backend

open Exec

/-- Each construction can decide the same model-existence question.
    Stop at the first answer. Declining every test is inconclusive.
    No default reading is inserted. -/
def runtimeModel? (ps : Registry.Table) (x : Request) : Option Bool :=
  constructorModel? ps x <|> BooleanModel.model? ps x <|> IntegerModel.model? ps x <|>
    MixedModel.model? ps x <|> PacketModel.model? ps x <|> TokenModel.model? ps x

variable {ps : Registry.Table} {x : Request} {answer : Bool}

theorem runtimeModel?_sound (priority : Choice → Formula → Option Nat)
    (observed : runtimeModel? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (runtime.registryStandard ps priority) x) := by
  simp [runtimeModel?] at observed
  rcases observed with a | ⟨_, b | ⟨_, c | ⟨_, d | ⟨_, e | ⟨_, f⟩⟩⟩⟩⟩
  · exact runtime_preserves.constructorModel?_sound priority a
  · exact BooleanModel.model?_sound priority b
  · exact IntegerModel.model?_sound priority c
  · exact MixedModel.model?_sound priority d
  · exact PacketModel.model?_sound priority e
  · exact TokenModel.model?_sound priority f

/-- Earlier branches can support the same signature. Every decision
    characterizes P3 for the same standard, so the answers coincide. -/
private theorem runtimeModel?_agrees
    (defined : runtimeModel? ps x ≠ none)
    (correct : answer = true ↔ P3 (runtime.registryStandard ps (fun _ _ => none)) x) :
    runtimeModel? ps x = some answer := by
  cases observed : runtimeModel? ps x with
  | none => exact False.elim (defined observed)
  | some b =>
    have eq := (runtimeModel?_sound (fun _ _ => none) observed).2.trans correct.symm
    exact congrArg some (Bool.eq_iff_iff.mpr eq)

theorem runtimeModel?_packet (packet : PacketModel.model? ps x = some answer) :
    runtimeModel? ps x = some answer :=
  runtimeModel?_agrees (by simp [runtimeModel?, packet])
    (PacketModel.model?_sound (fun _ _ => none) packet).2

theorem runtimeModel?_token (token : TokenModel.model? ps x = some answer) :
    runtimeModel? ps x = some answer :=
  runtimeModel?_agrees (by simp [runtimeModel?, token])
    (TokenModel.model?_sound (fun _ _ => none) token).2

theorem runtimeModel?_compiled (priority : Choice → Formula → Option Nat)
    (observed : runtimeModel? ps x = some true) :
    ∃ w : Frame, w.Realizes (runtime.registryStandard ps priority) x ∧
      (runtime.compile x).spec x.signature w.choice w.M := by
  obtain ⟨valid,iff⟩ := runtimeModel?_sound priority observed
  exact runtime_sound.compiled_model
    (supports_standard runtime (Registry.Admissible ps) (fun _ _ _ => True) priority)
    valid (iff.mp rfl)

/-- Same parsed request for the concrete frame witness and the
    universal finals theorem. The certificate may include cycles. -/
theorem runtimeModel?_source (priority : Choice → Formula → Option Nat)
    {text root initial : String} {rs : Readings} {budget : Nat} {report : Report} {fs : List Pat}
    (parsed : Parser.surfaceRequest text root initial rs = .ok (.accepted x))
    (observed : runtimeModel? ps x = some true)
    (ran : runtime.runSource text root initial rs budget = .ok (some report))
    (answer : report.answer = .finals fs) :
    let std := runtime.registryStandard ps priority
    Parser.SourceRequest text root initial rs x ∧ Parser.Surface.Checked text initial x ∧
    runtime.verifySource text root initial rs report = true ∧
    P1.Spec.Admissible x ∧ Writable x fs ∧ P2 std x fs ∧
    ∃ w : Frame, w.Realizes std x ∧ (runtime.compile x).spec x.signature w.choice w.M := by
  have laws : runtime.Supports (runtime.registryStandard ps priority) :=
    supports_standard runtime (Registry.Admissible ps) (fun _ _ _ => True) priority
  obtain ⟨y,_,source,written,_,replay,valid,writable,exactSet⟩ :=
    runtime_sound.source laws ran answer
  have same := source.unique (Parser.surfaceRequest_source parsed).1
  subst y
  exact ⟨source,written,replay,valid,writable,exactSet,runtimeModel?_compiled priority observed⟩

end KoreLean.Backend

namespace KoreLean.ModelCheck
open Rulings

def primitiveSupported (x : Request) : Bool :=
  BooleanModel.supports x || IntegerModel.supports x ||
    (MixedModel.supports x && MixedModel.conditionalSafe x.signature x.readings)

theorem primitive_deployable {p : Choice → Formula → Option Nat} {x : Request}
    (ok : primitiveSupported x = true) (h : P3 (baseP p) x) : Deployable p x := by
  obtain ⟨M,c,u,ext,law⟩ := h
  refine ⟨M,c,u,ext,law,?_⟩
  simp only [primitiveSupported, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with (bool | int) | ⟨mixed,safe⟩
  · have a := (BooleanModel.supported bool).2.1.toDeclarations.primitive
    apply a.structural law.text.attributes
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dom
    exact False.elim (a.absent dom (by decide))
  · have a := (IntegerModel.supported int).2.1
    apply a.structural law.text.attributes
    intro _ _ _ _ _ _ _ _ _ _ dom
    exact False.elim (a.absent dom (by decide))
  · exact (MixedModel.supported mixed).2.1.structural law.text.attributes
      (MixedModel.conditional_safe ext safe)

end KoreLean.ModelCheck
