import KoreLean.Logic
import KayoPrelude

namespace KayoBridge
open KoreLean KoreLean.Bridge

namespace Model

def standard : Standard := .withoutExtras (fun _ => True) (fun _ _ => 50)

def choice : Choice := fun key =>
  if key = Point.constructorMeaning.key then "no-confusion" else "one-value"

def base (x : Request) := TermModel.base standard x.signature choice

def frame (x : Request) := (base x).maximal

theorem realizes {x : Request} (clear : unopposed x.signature = true)
    (assigned : ExtendsReadings choice x.readings) (static : (base x).StaticRules) :
    (frame x).Realizes standard x :=
  ⟨rfl, rfl, assigned, Frame.maximal_lawful static trivial
    (TermModel.text (base x).Transition clear (by
      change choice Point.constructorMeaning.key = _
      decide) trivial trivial)⟩

def valuation (x : Request) : Valuation (frame x).M :=
  ⟨fun _ => TermModel.Term.extra, fun _ _ => False⟩

theorem hasStart {x : Request} (hw : (frame x).Realizes standard x)
    (live : Inhabits ((frame x).M.denotes (valuation x) x.start)) : HasStart standard x :=
  ⟨_, hw, valuation x, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, live⟩

end Model

end KayoBridge
