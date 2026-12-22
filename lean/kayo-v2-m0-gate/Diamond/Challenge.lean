module

public import KayoPrelude.V2
public import SrcSpec
public import OptIR.Spec
public import BatchedEmu.Impl

open KayoPrelude

public theorem OptIR.refines_srcSpec :
    Refines OptIR.optIR (SrcSpec.srcSpec.absorbUB (· = CommonAbi.divZeroCode)) := sorry

public theorem BatchedEmu.refines_optIR : Refines BatchedEmu.emu OptIR.optIR := sorry

public theorem Diamond.end_to_end :
    Refines BatchedEmu.emu (SrcSpec.srcSpec.absorbUB (· = CommonAbi.divZeroCode)) := sorry
