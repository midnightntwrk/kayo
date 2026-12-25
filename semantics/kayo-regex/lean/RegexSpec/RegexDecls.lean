module
public import KayoPrelude
public import RegexSpec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec
inductive ReBraceQuant where
  | NotQuant : ReBraceQuant
  | Valid : UInt64 → (Option UInt64) → UInt64 → ReBraceQuant
  | Invalid : ReBraceQuant
inductive ReGroupHeader where
  | Scoped : Bool → Bool → UInt64 → ReGroupHeader
  | Inline : Bool → Bool → UInt64 → ReGroupHeader
structure ReParseFrame where
  alts : (List Re)
  «prefix» : (List Re)
  ci : Bool
  dot_nl : Bool
  group_nodes : UInt64
  group_max_depth : UInt64
structure ReParseState where
  idx : UInt64
  alts : (List Re)
  «prefix» : (List Re)
  last : (Option Re)
  ci : Bool
  dot_nl : Bool
  group_nodes : UInt64
  last_nodes : UInt64
  group_max_depth : UInt64
  last_depth : UInt64
  stack_len : UInt64
  stack : (List ReParseFrame)
inductive ReParseStep where
  | More : ReParseState → ReParseStep
  | Done : (Option Re) → ReParseStep
structure RePrefixState where
  rs : (List Re)
  prev_non_ascii : Bool
  prev_w : Bool
  idx : UInt64
  best_end : UInt64
inductive RePrefixRes where
  | More : RePrefixState → RePrefixRes
  | Done : UInt64 → RePrefixRes
structure ReStepState where
  rs : (List Re)
  prev_non_ascii : Bool
  prev_w : Bool
  idx : UInt64
inductive ReStepRes where
  | More : ReStepState → ReStepRes
  | Done : Bool → ReStepRes

end KayoSpec.RegexSpec
