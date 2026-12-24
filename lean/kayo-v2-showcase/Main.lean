module

import ShowcaseGate.Gen

public def main : IO UInt32 :=
  KayoPlausible.runGate Showcase.Gen.laws Showcase.Gen.variants
