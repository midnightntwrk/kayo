import KoreLean.Builtins.Text.Search

namespace KoreLean.Builtin.Text

open Literal (Profile Decoder Codec)

/-- The outer option means the host declines the call. The inner option
    is the mathematical answer, where none asserts an empty relation. -/
structure Rule (p : Profile) (d : Domain) where
  key : String
  graph : Choice → p.Args → Option d.Carrier → Prop

variable {p : Profile} {d : Domain}

abbrev Rule.Answer (r : Rule p d) (rs : Readings) (a : p.Args) :=
  Option { result : Option d.Carrier // ∀ c, ExtendsReadings c rs → r.graph c a result }

def Rule.Law (r : Rule p d) (sig : Signature) (c : Choice) (M : Model) : Prop :=
  ∀ h ts s, Collections.Named sig h ts s r.key → domainName? sig s = some d.hook →
  ∀ (out : Representation d M s) a xs, p.represents sig M ts a xs →
  ∀ result, r.graph c a result →
  ∀ z, M.rel h xs z ↔ ∃ y, result = some y ∧ out.encode y = z

structure Entry (T : Signature → Choice → Theory) where
  key : String
  run : Host
  sound : ∀ sig rs c, ExtendsReadings c rs → ∀ M, T sig c M →
    ∀ call, CheckedCall sig call → call.key = key →
    ∀ ρ, CorrectResult M ρ call (run sig rs call)

variable {T : Signature → Choice → Theory}

def Rule.run (r : Rule p d) (reader : Decoder p) (writer : Codec d)
    (compute : ∀ rs a, r.Answer rs a) : Host := fun sig rs c =>
  if domainName? sig c.op.result = some d.hook then
    match reader.read sig c.args with
    | none => .unknown
    | some a =>
      match compute rs a with
      | none => .unknown
      | some result =>
        match result.val with
        | none => .undefined
        | some y => .value (.dv c.op.result (writer.write y))
  else .unknown

def Rule.entry (r : Rule p d) (reader : Decoder p) (writer : Codec d)
    (compute : ∀ rs a, r.Answer rs a)
    (models : ∀ sig c M, T sig c M → r.Law sig c M ∧ p.supports sig M ∧ Interprets d sig M) :
    Entry T where
  key := r.key
  run := r.run reader writer compute
  sound := by
    intro sig rs choice ext M laws call checked key ρ
    obtain ⟨law, support, output⟩ := models sig choice M laws
    unfold Rule.run
    split
    next domain =>
      cases read : reader.read sig call.args with
      | none => exact True.intro
      | some a =>
        obtain ⟨xs, rep, values⟩ := reader.sound sig M support call.args call.op.args
          checked.profile checked.operands a read
        obtain ⟨out⟩ := output _ checked.output domain
        simp only
        cases result : compute rs a with
        | none => exact True.intro
        | some ans =>
          have rel := law _ _ _ (Collections.named_for checked rfl rfl key) domain out a xs rep
            ans.val (ans.property choice ext)
          have graph : ∀ z, M.denotes ρ (.app call.op.head call.args) z ↔
              ∃ y, ans.val = some y ∧ out.encode y = z := by
            intro z
            rw [Model.denotes, Model.denote, Head.subst_id]
            constructor
            · rintro ⟨vs,hv,hz⟩
              rw [← (values ρ vs).mp hv] at hz
              exact (rel z).mp hz
            · exact fun h => ⟨xs, (values ρ xs).mpr rfl, (rel z).mpr h⟩
          simp only
          cases final : ans.val with
          | none =>
            rintro ⟨z,hz⟩
            obtain ⟨_,impossible,_⟩ := (graph z).mp hz
            rw [final] at impossible
            contradiction
          | some y =>
            intro z
            refine (graph z).trans (Iff.trans ?_ ((writer.written y).denotes out ρ z).symm)
            constructor
            · rintro ⟨v,hv,eq⟩
              rw [Option.some.inj (hv.symm.trans final)] at eq
              exact eq
            · exact fun eq => ⟨y, final, eq⟩
    next => exact True.intro

def dispatch (entries : List (Entry T)) : Host := fun sig rs call =>
  match entries.find? (fun e => call.key == e.key) with
  | none => .unknown
  | some e => e.run sig rs call

theorem dispatch_sound (index : ∀ sig c M, T sig c M → HookIndex sig)
    (entries : List (Entry T)) : (Plugin.mk T (dispatch entries)).Sound := by
  intro sig rs c ext M sorted laws h ps call ok ρ typed
  have checked := CheckedCall.of_call (index sig c M laws) ok
  change CorrectResult M ρ call (dispatch entries sig rs call)
  unfold dispatch
  cases found : entries.find? (fun e => call.key == e.key) with
  | none => exact True.intro
  | some e =>
    have matched := List.find?_some found
    exact e.sound sig rs c ext M laws call checked (eq_of_beq matched) ρ

end KoreLean.Builtin.Text
