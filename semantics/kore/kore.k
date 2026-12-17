requires "kore-syntax.k"
requires "kore-decls.k"
requires "kore-validate.k"
requires "kore-theory.k"
requires "kore-match.k"
requires "kore-step.k"
requires "kore-eval.k"
requires "kore-hooks.k"
requires "kore-string.k"
requires "kore-collections.k"
requires "kore-float.k"
requires "kore-mint.k"

module KORE-NATIVE
  imports KORE-NATIVE-DECLS
  imports KORE-NATIVE-VALIDATE
  imports KORE-NATIVE-THEORY
  imports KORE-NATIVE-MATCH
  imports KORE-NATIVE-STEP
  imports KORE-NATIVE-EVAL
  imports KORE-NATIVE-HOOKS
  imports KORE-NATIVE-STRING
  imports KORE-NATIVE-COLLECTIONS
  imports KORE-NATIVE-FLOAT
  imports KORE-NATIVE-MINT
endmodule
