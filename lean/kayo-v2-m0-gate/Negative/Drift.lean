module

public import KayoPrelude.V2
public import FoldiboySpec
public import FoldiboyBatched.Impl

open KayoPrelude

public theorem Foldiboy.batched_refines_hardware :
    Nonempty (SimUp Foldiboy.Impl.batched Foldiboy.Impl.batched) := ⟨SimUp.refl _⟩
