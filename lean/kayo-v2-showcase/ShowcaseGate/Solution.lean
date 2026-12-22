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

public theorem Showcase.zkvm_e2e_discharged (H : Hash) (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => (stage0 H).absorbUB (· = divZeroCode)) :=
  FriSidecar.thm_e2e_discharged H h_ro
