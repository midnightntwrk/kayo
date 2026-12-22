module

public import OptIR.Proofs
public import BatchedEmu.Proofs

open KayoPrelude

public theorem Diamond.end_to_end :
    Refines BatchedEmu.emu (SrcSpec.srcSpec.absorbUB (· = CommonAbi.divZeroCode)) :=
  BatchedEmu.refines_optIR.trans OptIR.refines_srcSpec
