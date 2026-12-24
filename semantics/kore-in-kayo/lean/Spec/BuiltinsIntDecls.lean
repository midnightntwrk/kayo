module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive HVal where
  | I : Int → HVal
  | B : Bool → HVal
  | S : (List Int) → HVal
  | Y : (List Int) → HVal
  | E : String → HVal
inductive Answer where
  | Val : HVal → Answer
  | NoValue : Answer
  | Past : Answer
  | Ticket : String → Answer
  | Choice : String → (List (String × Answer)) → Answer
inductive IntAnswer where
  | Value : Int → IntAnswer
  | NoValue : IntAnswer
  | Past : IntAnswer

end KayoSpec
