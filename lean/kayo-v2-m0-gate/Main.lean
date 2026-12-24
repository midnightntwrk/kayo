module

import FoldiboyGate.Gen
import Diamond.Gen

public def main : IO UInt32 :=
  KayoPlausible.runGate (Foldiboy.Gen.laws ++ Diamond.Gen.laws) Diamond.Gen.variants
