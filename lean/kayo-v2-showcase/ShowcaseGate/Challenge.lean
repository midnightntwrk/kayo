module

public import KayoPrelude.V2
public import CryptoSpec.Spec
public import OptIrPkg.Spec
public import BatchedRvPkg.Impl
public import ZkAirPkg.Air

open KayoPrelude CryptoSpec OptIrPkg BatchedRvPkg ZkAirPkg

public theorem CryptoSpec.stage0_adequate (H : Hash) (q : Req) :
    ∃ s s', (stage0 H).init q s ∧
      (stage0 H).EndsWith s (publicTrace (q.pubIo, commitDigest H q.key)) (.ret q (macSpec q)) s' :=
  sorry

public theorem CryptoSpec.stage0_det (H : Hash) : (stage0 H).Det := sorry

public theorem CryptoSpec.stage0_layerCompat (H : Hash) {F : Iface} (hi : Sem abi F Ev) :
    Sem.LayerCompat hi (stage0 H) := sorry

public theorem CryptoSpec.hashRO_satisfiable : ∃ H : Hash, HashROPremise H := sorry

public theorem CryptoSpec.stage0_ct (H : Hash) :
    NonInterferent (stage0 H) (CryptoSpec.disclosed H) traceLeak := sorry

public theorem CryptoSpec.stage0_cycle_ct (H : Hash) :
    NonInterferent (stage0 H) (CryptoSpec.disclosed H) cycleLeak := sorry

public theorem OptIrPkg.refines_stage0 (H : Hash) :
    Refines (optIR H) ((stage0 H).absorbUB (· = divZeroCode)) := sorry

public theorem OptIrPkg.hedge_stage0 (H : Hash) :
    Nonempty (HEdge ((optIR H).onDomain UBFree) ((stage0 H).onDomain UBFree)
      (CryptoSpec.disclosed H) (CryptoSpec.disclosed H)) := sorry

public theorem OptIrPkg.ct_stage1 (H : Hash) :
    NonInterferent ((optIR H).onDomain UBFree) (CryptoSpec.disclosed H) traceLeak := sorry

public theorem BatchedRvPkg.refines_optIR (H : Hash) : Refines (batched H) (optIR H) := sorry

public theorem BatchedRvPkg.hedge_optIR (H : Hash) :
    Nonempty (HEdge (batched H) (optIR H) (BatchedRvPkg.disclosed H) (CryptoSpec.disclosed H)) :=
  sorry

public theorem BatchedRvPkg.event_before_trap (H : Hash) :
    (∃ s s', (batched H).init trapReq s ∧
      (batched H).EndsWith s [.cycle, .out (commitDigest H 5)]
        (.ret trapReq (.fail msgZeroCode)) s') ∧
    (∃ t t', (stage0 H).init trapReq t ∧
      (stage0 H).EndsWith t [.cycle, .out (commitDigest H 5)]
        (.ret trapReq (.fail msgZeroCode)) t') := sorry

public theorem ZkAirPkg.sound_assuming (h_fri : FriFoldingPremise) (H : Hash)
    (h_ro : HashROPremise H) : ProbRef ε (zkAir H) (fun _ => batched H) := sorry

public theorem ZkAirPkg.e2e_assuming (h_fri : FriFoldingPremise) (H : Hash)
    (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => (stage0 H).absorbUB (· = divZeroCode)) := sorry

public theorem FriSidecar.fri_folding : FriFoldingPremise := sorry

public theorem FriSidecar.thm_e2e_discharged (H : Hash) (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => (stage0 H).absorbUB (· = divZeroCode)) := sorry

public theorem Showcase.ct_transfers_stages_0_to_2 (H : Hash) :
    NonInterferent ((batched H).onDomain UBFree) (BatchedRvPkg.disclosed H) traceLeak := sorry

public theorem Showcase.cycle_ct_transfers_stages_0_to_2 (H : Hash) :
    NonInterferent ((batched H).onDomain UBFree) (BatchedRvPkg.disclosed H) cycleLeak := sorry

public theorem Showcase.functional_e2e_0_to_2 (H : Hash) :
    Refines (batched H) ((stage0 H).absorbUB (· = divZeroCode)) := sorry

public theorem Showcase.batched_adequate_on_ubFree (H : Hash) (q : Req) (hq : UBFree q) :
    ∃ s s', (batched H).init q s ∧
      (batched H).EndsWith s (publicTrace (q.pubIo, commitDigest H q.key))
        (.ret q (macSpec q)) s' := sorry

public theorem Showcase.layer_over_stage0 (H : Hash) {F : Iface} (hi : Sem abi F Ev)
    (ht : hi.Total) :
    Refines (hi.layer (stage0 H)) (hi.layer ((stage0 H).absorbUB (· = divZeroCode))) := sorry

public theorem Showcase.layer_optIR_over_stage0 (H : Hash) {F : Iface} (hi : Sem abi F Ev)
    (ht : hi.Total) :
    Refines (hi.layer (optIR H)) (hi.layer ((stage0 H).absorbUB (· = divZeroCode))) := sorry

public theorem Showcase.zkvm_e2e_discharged (H : Hash) (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => (stage0 H).absorbUB (· = divZeroCode)) := sorry
