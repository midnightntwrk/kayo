import KayoPlausible.Testable
import Lean.Data.Json

namespace KayoPlausible

structure Diagnostic where
  name : String
  result : CheckResult
  deriving Repr

def falsifyLaw {P : Sort _} (name : String) (cfg : Config) (prop : P) [Testable prop] :
    Diagnostic :=
  ⟨name, check cfg prop⟩

instance : ToString Diagnostic where
  toString d := match d.result with
    | .passed n => s!"PASS {d.name} ({n} tests)"
    | .gaveUp n => s!"GAVE UP {d.name} ({n} discards)"
    | .falsified w k seed => s!"FALSIFIED {d.name} [{w}] ({k} shrinks, seed {seed})"

open Lean in
instance : ToJson Diagnostic where
  toJson d :=
    let fields := match d.result with
      | .passed n => [("status", toJson "passed"), ("tests", toJson n)]
      | .gaveUp n => [("status", toJson "gaveUp"), ("discards", toJson n)]
      | .falsified w k seed =>
        [("status", toJson "falsified"), ("witness", toJson w),
         ("shrinkSteps", toJson k), ("seed", toJson (toString seed))]
    Json.mkObj (("name", toJson d.name) :: fields)

end KayoPlausible
