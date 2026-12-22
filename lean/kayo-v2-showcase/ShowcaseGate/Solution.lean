module

public import CryptoSpec.Ct
public import CryptoSpec.Witness
public import OptIrPkg.Proofs
public import BatchedRvPkg.Proofs
public import ZkAirPkg.Sound
public import FriSidecar.Folding

open KayoPrelude CryptoSpec OptIrPkg BatchedRvPkg ZkAirPkg

public theorem Showcase.ct_transfers_stages_0_to_2 (H : Hash) :
    NonInterferent ((batched H).onDomain UBFree) (BatchedRvPkg.disclosed H) traceLeak :=
  HEdge.transfer₂ ((BatchedRvPkg.edge H).onDomain UBFree) (OptIrPkg.edge H)
    ((stage0_ct H).onDomain UBFree)

public theorem Showcase.cycle_ct_transfers_stages_0_to_2 (H : Hash) :
    NonInterferent ((batched H).onDomain UBFree) (BatchedRvPkg.disclosed H) cycleLeak :=
  HEdge.transfer₂ ((BatchedRvPkg.edge H).onDomain UBFree) (OptIrPkg.edge H)
    ((stage0_cycle_ct H).onDomain UBFree)

public theorem Showcase.functional_e2e_0_to_2 (H : Hash) :
    Refines (batched H) ((stage0 H).absorbUB (· = divZeroCode)) :=
  (BatchedRvPkg.refines_optIR H).trans (OptIrPkg.refines_stage0 H)

public theorem Showcase.batched_adequate_on_ubFree (H : Hash) (q : Req) (hq : UBFree q) :
    ∃ s s', (batched H).init q s ∧
      (batched H).EndsWith s (publicTrace (q.pubIo, commitDigest H q.key))
        (.ret q (macSpec q)) s' := by
  obtain ⟨sim⟩ := ((stage0_ubFree H).refines (Showcase.functional_e2e_0_to_2 H)).toSimDown
    ((stage0_det H).onDomain UBFree)
  obtain ⟨s, s', hi, he⟩ := stage0_adequate H q
  obtain ⟨t, t', hti, hte⟩ := sim.behav (q := q) ⟨True.intro, hq⟩ ⟨hq, hi⟩ he.toDomain
  exact ⟨t, t', hti.2, hte.ofDomain⟩

public theorem Showcase.layer_over_stage0 (H : Hash) {F : Iface} (hi : Sem abi F Ev)
    (ht : hi.Total) :
    Refines (hi.layer (stage0 H)) (hi.layer ((stage0 H).absorbUB (· = divZeroCode))) :=
  Refines.layer (Refines.refl ht) ((Refines.refl (stage0_total H)).absorbUB _)
    (stage0_layerCompat H hi)

public theorem Showcase.layer_optIR_over_stage0 (H : Hash) {F : Iface} (hi : Sem abi F Ev)
    (ht : hi.Total) :
    Refines (hi.layer (optIR H)) (hi.layer ((stage0 H).absorbUB (· = divZeroCode))) :=
  Refines.layer (Refines.refl ht) (OptIrPkg.refines_stage0 H) (machine_layerCompat hi)

public theorem Showcase.zkvm_e2e_discharged (H : Hash) (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => (stage0 H).absorbUB (· = divZeroCode)) :=
  FriSidecar.thm_e2e_discharged H h_ro
