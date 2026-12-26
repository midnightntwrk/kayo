import KoreLean.Proofs.RuleAliases
import KoreLean.Proofs.WordRule
import KoreLean.Proofs.VacantCast
import KoreLean.Proofs.Structural.Finals
import KoreLean.Proofs.HeldImage
import KoreLean.Proofs.SetImage
import KoreLean.Rulings.ProjectionDomainProof
import KoreLean.Proofs.ListFrame
import KoreLean.Rulings.ConditionalProof
import KoreLean.Rulings.AlgebraProof
import KoreLean.Rulings.MembershipProof
import KoreLean.Rulings.ExhaustionProof
import KoreLean.Rulings.SharedValueProof
import KoreLean.Rulings.SinglePointProof
import KoreLean.Rulings.Structural
import KoreLean.Rulings.HeldModel
import KoreLean.Proofs.Diagnostic.CollectionClash
import KoreLean.Rulings.BranchModel
import KoreLean.Rulings.UnfixedModel
import KoreLean.Rulings.Gaps

namespace KoreLean

open Rulings

theorem Exec.verified_undetermined {x : Request} {id : String} {host : Exec.HostCompiler}
    {e : Exec.Evidence} {ps : Registry.Table} {priority : Choice → Formula → Option Nat}
    (rules : Judgments) (ok : Exec.verify host x ⟨.undetermined id,e⟩ = true) :
    (catalogueFor Backend.runtime (Structural.standard (Split.std ps priority)) rules).Holds x (.undetermined id) := by
  cases e with
  | split q => exact Split.verified rules ok
  | loose q => exact Loose.verified rules ok
  | branch q => exact Branch.verified rules ok
  | unfixed q => exact Unfixed.verified rules ok
  | held q => exact Held.verified rules ok
  | wordRule q => exact WordRule.verified rules ok
  | _ => cases h : P1.refusal x <;> simp [Exec.verify,h] at ok

theorem Rulings.Gaps.detect_sound_at
    {b : Backend} {std : Standard} {rules : Judgments}
    {fallback : Exec.Detector}
    (src : Gaps.GapSource)
    (other : Exec.Detector.Sound
      (catalogueFor b std rules) fallback)
    (x : Request)
    (valid : (catalogueFor b std rules).valid x)
    (fs : List Pat) (e : End)
    (held : (catalogueFor b std rules).Holds x (.finals fs))
    (found :
      Gaps.detect src (b.host x) fallback x fs = some e) :
    (catalogueFor b std rules).Holds x e := by
  unfold Gaps.detect at found
  split at found
  next hit eq =>
    obtain ⟨rfl, member⟩ := Gaps.registered_ticket found
    exact ⟨member, .gap fs _ held.1 held.2 (Gaps.findGap_sound eq)⟩
  · exact other x valid fs e held found

theorem Rulings.Gaps.runtime_eq (text : Gaps.GapSource) (x : Request) :
    Gaps.runtimeDetector text (Backend.cache x) (Backend.runtime.host x) x =
      Gaps.detect text (Backend.runtime.host x) CollectionClash.detector x := by
  funext fs
  unfold Gaps.runtimeDetector Gaps.detect
  split <;> rfl

/-- Replay at the command line covers all three sources of a negative P3
    conclusion, including a collection law checked at graph settlement. -/
theorem Exec.confirmed_no_model (priority : Choice → Formula → Option Nat)
    {x : Request} {ids : Reasons} {e : Exec.Evidence} {text : Gaps.GapSource}
    (rules : Judgments)
    (ok : Exec.confirm (Gaps.runtimeDetector text (Backend.cache x) (Backend.runtime.host x))
      Backend.runtime.host x ⟨.noModel ids,e⟩ = true) :
    P1.Answerable x ∧
    (catalogueFor Backend.runtime (Structural.deployed priority) rules).Holds x (.noModel ids) := by
  have laws := Backend.deployed_support priority
  cases e with
  | graph rows =>
    obtain ⟨checked,detected⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,held⟩ := Backend.runtime_sound.graph laws checked
    have sound := Gaps.detect_sound_at text (CollectionClash.sound priority rules)
    have issued := beq_iff_eq.mp detected
    rw [Gaps.runtime_eq] at issued
    exact ⟨(P1.Spec.answerable_iff x).mpr valid, sound x valid _ _ held issued⟩
  | clash f =>
    obtain ⟨valid,names,impossible⟩ := Exec.verified_clash Backend.runtime_sound laws
      (x := x) (f := f) (ids := ids) ok
    exact ⟨valid,fun id mem => .inr (.inr (.inl (names id mem))),impossible⟩
  | contradiction f =>
    have impossible := Exec.verified_no_model (std := Structural.deployed priority) (x := x) (ids := ids) (f := f)
      (host := Backend.runtime.host) ok
    cases hx : P1.refusal x with
    | none =>
      simp only [Exec.confirm,Exec.verify,hx,Bool.and_eq_true,beq_iff_eq] at ok
      refine ⟨(P1.refusal_none x).mp hx,fun id mem => ?_,impossible⟩
      rw [ok.1] at mem
      cases hc : inconsistent? x.signature with
      | none => simp [hc] at ok
      | some g => exact (List.mem_singleton.mp mem).symm ▸ citation hc
    | some id => simp [Exec.confirm, Exec.verify,hx] at ok
  | _ => cases h : P1.refusal x <;> simp [Exec.confirm,Exec.verify,h] at ok

open Exec Exec.Normalize Exec.Guards

theorem Rulings.Structural.cited {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es}
    (ok : Structural.citations (Context.make x (Backend.runtime.host x)) = some es) :
    ¬ P3 (Structural.standard std) x := by
  have support : Backend.runtime.Supports (Structural.standard std) := laws
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨Structural.standard std,x.signature,c,M,u⟩
  have hw : w.Realizes (Structural.standard std) x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis support valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  have eqs := indexes (host := Backend.runtime.host x) valid hw
  have extra : Structural.Laws x.signature c M := lawful.text.extra.2
  have facts := Separation.facts valid ext lawful.text b sep eqs sorted
    (fun _ typed check => Context.injective_sound (host := Backend.runtime.host x) valid hw typed check)
    extra.separation
  unfold Structural.citations at ok
  split at ok
  next hit =>
    simp only [Structural.totalWorld,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hit
    obtain ⟨⟨mode,dom⟩,d,_,key,mem,⟨⟨⟨⟨⟨attr,total⟩,fn⟩,head⟩,decl⟩,args⟩,off⟩ := hit
    have world := (show Backend.conversions.hooks x.signature c M from support.laws hw).2.2.1
    have inhabit (ts : List KSort) (good : ts.all (x.signature.sortOK []) = true) :
        ∃ xs, M.TypedArgs ts xs := by
      induction ts with
      | nil => exact ⟨[],trivial⟩
      | cons a ts ih =>
        obtain ⟨ty,tail⟩ := Bool.and_eq_true_iff.mp good
        obtain ⟨y,hy⟩ := b.model.nonempty a ty
        obtain ⟨ys,hys⟩ := ih tail
        exact ⟨y::ys,hy,hys⟩
    obtain ⟨xs,typed⟩ := inhabit d.args args
    have op := of_decide_eq_true decl
    obtain ⟨y,rel⟩ := lawful.text.attributes.totalBound _ _ op total (.inl (.inl fn)) xs typed
    exact world.empty dom (Builtin.World.extended ext mode) ⟨d.name,[]⟩ d.args d.result key ⟨d,op,attr⟩
      (List.mem_append_right _ mem) rfl head off xs typed y rel
  split at ok
  next hit =>
    simp only [Structural.totalMake,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨d,_,bad⟩ := List.any_eq_true.mp hit.2
    split at bad
    next t _ _ =>
      simp only [Bool.and_eq_true,beq_iff_eq] at bad
      obtain ⟨⟨⟨⟨⟨⟨⟨key,total⟩,fn⟩,decl⟩,input⟩,out⟩,lib⟩,ty⟩ := bad
      have op := of_decide_eq_true decl
      obtain ⟨a,ca,_,none⟩ := extra.partialMake (ext.of_selected hit.1) _ _ _
        ⟨d,op,key⟩ input out lib (-1) (by decide)
      obtain ⟨i,ci⟩ := b.model.nonempty _ ty
      obtain ⟨y,rel⟩ := lawful.text.attributes.totalBound _ _ op total (.inl (.inl fn))
        [a,i] ⟨ca,ci,trivial⟩
      exact none i ci y rel
    next => contradiction
  split at ok
  next found =>
    have written := Written.Indexed.of_frame valid hw
    exact Generation.impossible b sep eqs lawful.text extra.generation ext sorted
      ⟨fun _ mem => written.functional mem,fun _ _ mem => written.disjoint mem⟩ found
  next =>
    split at ok
    next found => exact Separation.impossible facts found
    next =>
      split at ok
      next found => exact Algebra.impossible facts extra.algebra sep eqs found
      next => exact Conditional.impossible facts extra.conditional lawful.text.attributes ext ok

theorem Rulings.Structural.member {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es}
    (ok : Membership.citations (Backend.runtime.host x) x = some es) :
    ¬ P3 (Structural.standard std) x := by
  have support : Backend.runtime.Supports (Structural.standard std) := laws
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨Structural.standard std,x.signature,c,M,u⟩
  have hw : w.Realizes (Structural.standard std) x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis support valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  have eqs := indexes (host := Backend.runtime.host x) valid hw
  have extra : Structural.Laws x.signature c M := lawful.text.extra.2
  have facts := Separation.facts valid ext lawful.text b sep eqs sorted
    (fun _ typed check => Context.injective_sound (host := Backend.runtime.host x) valid hw typed check)
    extra.separation
  obtain ⟨_,check⟩ := Membership.found ok
  exact Membership.impossible facts sep eqs check

theorem Rulings.Structural.exhausted {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es}
    (ok : Exhaustion.citations (Backend.runtime.host x) x = some es) :
    ¬ P3 (Structural.standard std) x := by
  have support : Backend.runtime.Supports (Structural.standard std) := laws
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨Structural.standard std,x.signature,c,M,u⟩
  have hw : w.Realizes (Structural.standard std) x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis support valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  have eqs := indexes (host := Backend.runtime.host x) valid hw
  obtain ⟨_,check⟩ := Exhaustion.found ok
  exact Exhaustion.impossible b sep eqs lawful.text ext sorted check

theorem Rulings.Structural.shared {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es}
    (ok : SharedValue.citations (Backend.runtime.host x) x = some es) :
    ¬ P3 (Structural.standard std) x := by
  have support : Backend.runtime.Supports (Structural.standard std) := laws
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨Structural.standard std,x.signature,c,M,u⟩
  have hw : w.Realizes (Structural.standard std) x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis support valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  have eqs := indexes (host := Backend.runtime.host x) valid hw
  have extra : Structural.Laws x.signature c M := lawful.text.extra.2
  have facts := Separation.facts valid ext lawful.text b sep eqs sorted
    (fun _ typed check => Context.injective_sound (host := Backend.runtime.host x) valid hw typed check)
    extra.separation
  obtain ⟨_,check⟩ := SharedValue.found ok
  exact SharedValue.impossible facts check

theorem Rulings.Structural.pointed {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es}
    (ok : SinglePoint.citations (Backend.runtime.host x) x = some es) :
    ¬ P3 (Structural.standard std) x := by
  have support : Backend.runtime.Supports (Structural.standard std) := laws
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨Structural.standard std,x.signature,c,M,u⟩
  have hw : w.Realizes (Structural.standard std) x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis support valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  obtain ⟨_,check⟩ := SinglePoint.found ok
  exact SinglePoint.impossible b sep lawful.text ext sorted check

theorem Rulings.Structural.packed {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es}
    (ok : Separation.packedCitations (Backend.runtime.host x) x = some es) :
    ¬ P3 (Structural.standard std) x := by
  have support : Backend.runtime.Supports (Structural.standard std) := laws
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨Structural.standard std,x.signature,c,M,u⟩
  have hw : w.Realizes (Structural.standard std) x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis support valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  have eqs := indexes (host := Backend.runtime.host x) valid hw
  have extra : Structural.Laws x.signature c M := lawful.text.extra.2
  have facts := Separation.facts valid ext lawful.text b sep eqs sorted
    (fun _ typed check => Context.injective_sound (host := Backend.runtime.host x) valid hw typed check)
    extra.separation
  exact Separation.packed_impossible facts (Separation.packed_found ok)

theorem Rulings.Structural.detect_sound {std : Standard} (laws : Backend.runtime.Supports std)
    (rules : Judgments) {x : Request} {e : End} (valid : P1.Answerable x)
    (hit : Structural.detect (Backend.runtime.host x) x = some e) :
    (catalogueFor Backend.runtime (Structural.standard std) rules).Holds x e := by
  unfold Structural.detect at hit
  obtain ⟨_,found,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,cited,out⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj out
  refine ⟨fun id mem => .inr (.inr (.inl (Refute.citing_bears cited id mem))),?_⟩
  unfold Structural.named at found
  cases whole : Structural.citations (Context.make x (Backend.runtime.host x)) with
  | some es =>
    rw [whole] at found
    exact Structural.cited laws valid whole
  | none =>
    rw [whole] at found
    cases listed : Membership.citations (Backend.runtime.host x) x with
    | some es =>
      rw [listed] at found
      exact Structural.member laws valid listed
    | none =>
      rw [listed] at found
      cases spent : Exhaustion.citations (Backend.runtime.host x) x with
      | some es =>
        rw [spent] at found
        exact Structural.exhausted laws valid spent
      | none =>
        rw [spent] at found
        cases joint : SharedValue.citations (Backend.runtime.host x) x with
        | some es =>
          rw [joint] at found
          exact Structural.shared laws valid joint
        | none =>
          rw [joint] at found
          cases single : SinglePoint.citations (Backend.runtime.host x) x with
          | some es =>
            rw [single] at found
            exact Structural.pointed laws valid single
          | none =>
            rw [single] at found
            cases pack : Separation.packedCitations (Backend.runtime.host x) x with
            | some es => exact Structural.packed laws valid pack
            | none =>
              rw [pack] at found
              have support : Backend.runtime.Supports (Structural.standard std) := laws
              cases ls : ListImages.citations (Context.make x (Backend.runtime.host x)) with
              | some es => exact ListImages.cited support valid ls
              | none =>
                rw [ls] at found
                obtain ⟨_,checked,rfl⟩ := ProjectionDomain.witness found
                exact ProjectionDomain.contradiction_of_check support valid checked

theorem Rulings.Structural.replay_sound {std : Standard} (laws : Backend.runtime.Supports std)
    (rules : Judgments) {x : Request} {e : End}
    (ok : Structural.replay (Backend.runtime.host x) x e = true) :
    (catalogueFor Backend.runtime (Structural.standard std) rules).Holds x e := by
  simp only [Structural.replay,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  have valid := (P1.refusal_none x).mp ok.1
  rcases Bool.or_eq_true_iff.mp ok.2 with clash|early
  · exact Structural.detect_sound laws rules valid (eq_of_beq clash)
  have stationary := (Bool.and_eq_true_iff.mp early).2
  rcases Bool.or_eq_true_iff.mp stationary with vacant|stationary
  · have hit := eq_of_beq vacant
    unfold VacantCast.detect at hit
    split at hit
    next good =>
      cases Option.some.inj hit
      obtain ⟨checked,write⟩ := Bool.and_eq_true_iff.mp good
      exact ⟨(writable_iff _ _).mp write,VacantCast.sound (std := Structural.standard std) laws valid checked⟩
    next => contradiction
  rcases Bool.or_eq_true_iff.mp stationary with stationary|paired
  · have found := eq_of_beq stationary
    unfold Stationary.detect at found
    split at found
    next good =>
      cases Option.some.inj found
      obtain ⟨checked,write⟩ := Bool.and_eq_true_iff.mp good
      have support : Backend.runtime.Supports (Structural.standard std) := laws
      exact ⟨(writable_iff _ _).mp write,Stationary.sound support valid checked⟩
    next => contradiction
  rcases Bool.or_eq_true_iff.mp paired with paired|slice
  · obtain ⟨fs,rfl,write,p2⟩ := SetImage.sound (std := Structural.standard std) laws valid (eq_of_beq paired)
    exact ⟨write,p2⟩
  rcases Bool.or_eq_true_iff.mp slice with slice|held
  · obtain ⟨fs,rfl,write,p2⟩ := SetImage.sliced_sound (std := Structural.standard std) laws valid (eq_of_beq slice)
    exact ⟨write,p2⟩
  · obtain ⟨fs,rfl,write,p2⟩ := HeldImage.sound (std := Structural.standard std) laws valid (eq_of_beq held)
    exact ⟨write,p2⟩

/-- Specialize both the cache and host to the request being judged. -/
def Rulings.Structural.runtime (text : Gaps.GapSource) : Detector := fun x =>
  Structural.detector text (Backend.cache x) (Backend.runtime.host x) x

theorem Rulings.Structural.sound (priority : Choice → Formula → Option Nat)
    (rules : Judgments) (text : Gaps.GapSource) :
    Detector.Sound (catalogueFor Backend.runtime (Structural.deployed priority) rules)
      (Structural.runtime text) := by
  have support : Backend.runtime.Supports (Structural.deployed priority) := Backend.deployed_support priority
  intro x valid fs e held issued
  unfold Structural.runtime Structural.detector at issued
  have ok := (P1.Spec.answerable_iff x).mpr valid
  cases clash : Structural.detect (Backend.runtime.host x) x with
  | some answer =>
    rw [clash] at issued
    exact Structural.detect_sound (std := Split.std Registry.parameters priority) support rules ok (clash.trans issued)
  | none =>
    rw [clash] at issued
    cases reduced : Finals.detect (Backend.runtime.host x) x fs with
    | some answer =>
      rw [reduced] at issued
      have extra (w : Frame) (hw : w.Realizes (Structural.deployed priority) x) :
          Collapse.Extra x.signature x.readings w.M := by
        have text := hw.2.2.2.text
        rw [hw.1,hw.2.1] at text
        exact ⟨⟨w.choice,hw.2.2.1,text.extra.2.images⟩,text.extra.2.cycle,⟨w.choice,hw.2.2.1,text.extra.2.terms⟩,text.extra.2.lookup,w.choice,hw.2.2.1,text.extra.2.localCover⟩
      have family (w : Frame) (hw : w.Realizes (Structural.deployed priority) x) :
          Family.Laws x.signature w.choice w.M := by
        have text := hw.2.2.2.text
        rw [hw.1,hw.2.1] at text
        exact text.extra.2.family
      obtain ⟨_,rfl,write,exactEnd⟩ := Finals.sound support ok family extra held.2 (reduced.trans issued)
      exact ⟨write,exactEnd⟩
    | none =>
      rw [reduced] at issued
      change Gaps.runtimeDetector _ _ _ _ _ = some e at issued
      rw [Gaps.runtime_eq] at issued
      exact Gaps.detect_sound_at text (CollectionClash.sound priority rules)
        x valid fs e held issued

theorem Backend.structural_judged (priority : Choice → Formula → Option Nat)
    (rules : Judgments) (text : Gaps.GapSource) :
    Obligations.T3 (catalogueFor Backend.runtime (Structural.deployed priority) rules)
      (fun x => Exec.judge (Structural.runtime text) Backend.runtime.host x) :=
  Rulings.t3_judged (std := Structural.deployed priority) Backend.runtime_sound (Backend.deployed_support priority) rules
    (Structural.sound priority rules text)

/-- Command-line replay under the extra conventions. All earlier diagnostics
    retain their original proofs. -/
theorem Exec.confirmed_structural_no_model (priority : Choice → Formula → Option Nat)
    {x : Request} {ids : Reasons} {e : Exec.Evidence} {text : Gaps.GapSource}
    (rules : Judgments)
    (ok : Exec.confirm (Structural.detector text (Backend.cache x) (Backend.runtime.host x))
      Backend.runtime.host x ⟨.noModel ids,e⟩ = true) :
    P1.Answerable x ∧
    (catalogueFor Backend.runtime (Structural.deployed priority) rules).Holds x (.noModel ids) := by
  have support : Backend.runtime.Supports (Structural.deployed priority) := Backend.deployed_support priority
  cases e with
  | graph rows =>
    obtain ⟨checked,detected⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,held⟩ := Backend.runtime_sound.graph support checked
    exact ⟨(P1.Spec.answerable_iff x).mpr valid,
      Structural.sound priority rules text x valid _ _ held (beq_iff_eq.mp detected)⟩
  | clash f => exact Exec.confirmed_no_model priority (text := text) (e := .clash f) rules ok
  | contradiction f =>
    exact Exec.confirmed_no_model priority (text := text) (e := .contradiction f) rules ok
  | _ => cases h : P1.refusal x <;> simp [Exec.confirm,Exec.verify,h] at ok

/-- A replayed unwritable answer gives a model of the same structural
    standard used to interpret its certificate, for every priority policy. -/
theorem Exec.confirmed_structural_unwritable (priority : Choice → Formula → Option Nat)
    {x : Request} {s : KSort} {id : String} {e : Exec.Evidence} {text : Gaps.GapSource}
    (rules : Judgments)
    (ok : Exec.confirm (Structural.detector text (Backend.cache x) (Backend.runtime.host x))
      Backend.runtime.host x ⟨.unwritable s id,e⟩ = true) :
    (catalogueFor Backend.runtime (Structural.deployed priority) rules).Holds x (.unwritable s id) ∧
    P3 (Structural.standard (Split.std Registry.parameters priority)) x := by
  cases e with
  | graph rows =>
    obtain ⟨checked,detected⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,held⟩ := Backend.runtime_sound.graph (Backend.deployed_support priority) checked
    have result := Structural.sound priority rules text x valid _ _ held (beq_iff_eq.mp detected)
    exact ⟨result, Exec.unwritable_model result⟩
  | _ => cases h : P1.refusal x <;> simp [Exec.confirm,Exec.verify,h] at ok

end KoreLean

namespace KoreLean.Parser.RuleAliases
open Exec Rulings

/-- An early structural end of the elaborated request, traced to the
    checked source. -/
theorem structural {std : Standard} (laws : Backend.runtime.Supports std) (rules : Judgments)
    {text root start : String} {rs : Readings} {x y : Request} {e : End}
    (parsed : read text root start rs = .ok (.accepted x y))
    (replay : Structural.replay (Backend.runtime.host y) y e = true) :
    (SourceRequest text root start rs x ∧ Surface.Checked text start x ∧
      P1.Answerable x ∧ Elaborates (theoryInput text x) y) ∧
    (catalogueFor Backend.runtime (Structural.standard std) rules).Holds y e :=
  have s := source parsed
  ⟨⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1⟩,Structural.replay_sound laws rules replay⟩

/-- A settled inconsistency of the elaborated request, traced to the
    checked source. -/
theorem settled {priority : Choice → Formula → Option Nat} (rules : Judgments)
    {text root start : String} {rs : Readings} {x y : Request} {ids : Reasons} {e : Exec.Evidence}
    (parsed : read text root start rs = .ok (.accepted x y))
    (ok : Exec.confirm (Structural.detector ⟨text, start⟩ (Backend.cache y) (Backend.runtime.host y))
      Backend.runtime.host y ⟨.noModel ids,e⟩ = true) :
    (SourceRequest text root start rs x ∧ Surface.Checked text start x ∧
      P1.Answerable x ∧ Elaborates (theoryInput text x) y) ∧
    (catalogueFor Backend.runtime (Structural.deployed priority) rules).Holds y (.noModel ids) :=
  have s := source parsed
  ⟨⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1⟩,(Exec.confirmed_structural_no_model priority rules ok).2⟩

end KoreLean.Parser.RuleAliases
