import KoreLean.Parser.Disjunction
import KoreLean.Theory

namespace KoreLean.CellErratum.Source

open Parser.Disjunction (tag erase formula)

def eraseAlias (row : String × SymbolDecl × Pat × Pat) : String × SymbolDecl × Pat × Pat :=
  let (name, decl, left, right) := row
  (name, {decl with attrs := decl.attrs.map erase}, erase left, erase right)

/-- The original occurrence order matters. Two written axioms can
    have the same normalized formula, while only one is omitted. -/
structure Views where
  normal : Signature
  written : Signature

namespace Views

def rawPlan (v : Views) : Plan :=
  { plan v.normal with aliases := (plan v.written).aliases }

def retainedBy (p : Plan) (f : Formula) : Bool :=
  match p.inspect f with
  | .ok none => true
  | _ => false

def keptBy (p : Plan) (f : Formula) : Bool :=
  match p.inspect f with
  | .ok (some _) => false
  | _ => true

def restored (v : Views) (f : Formula) : Bool :=
  keptBy v.rawPlan f && !kept v.normal (formula f)

/-- The extra constraints can restore a missing assertion but cannot
    remove one that a normalized model already requires. Check that
    direction on every pair. Unknown expansions stay in the model. -/
def verify (v : Views) : Bool :=
  let raw := v.rawPlan
  let norm := plan v.normal
  decide (v.written.axioms.map formula = v.normal.axioms) &&
    decide (raw.aliases.map eraseAlias = norm.aliases) &&
    raw.aliases.all (fun row => row.1 != tag) &&
    v.written.axioms.all (fun f => keptBy raw f || !keptBy norm (formula f))

structure Aligned (v : Views) : Prop where
  axioms : v.written.axioms.map formula = v.normal.axioms
  aliases : v.rawPlan.aliases.map eraseAlias = (plan v.normal).aliases
  protectedName : ∀ row ∈ v.rawPlan.aliases, row.1 ≠ tag
  compatible : ∀ f ∈ v.written.axioms,
    kept v.normal (formula f) = true → keptBy v.rawPlan f = true

theorem align {v : Views} (ok : v.verify = true) : v.Aligned := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨⟨axioms, aliases⟩, names⟩, keep⟩ := ok
  refine ⟨axioms, aliases, names, ?_⟩
  intro f mem yes
  have check := keep f mem
  change keptBy (plan v.normal) (formula f) = true at yes
  simpa [yes] using check

theorem Aligned.normal {v : Views} (a : v.Aligned) {f : Formula}
    (written : f ∈ v.written.axioms) : formula f ∈ v.normal.axioms :=
  by
    rw [← a.axioms]
    exact List.mem_map.mpr ⟨f, written, rfl⟩

theorem Aligned.original {v : Views} (a : v.Aligned) {f : Formula}
    (mem : f ∈ v.normal.axioms) : ∃ g ∈ v.written.axioms, formula g = f := by
  rw [← a.axioms] at mem
  exact List.mem_map.mp mem

theorem Aligned.no_alias {v : Views} (a : v.Aligned) :
    v.rawPlan.aliases.lookup tag = none := by
  exact List.lookup_eq_none_iff.mpr fun row mem =>
    bne_iff_ne.mpr (Ne.symm (a.protectedName row mem))

/-- Report one decision per written occurrence. The ordinal is the
    index in the selected module closure's list of axioms. -/
structure Decision where
  ordinal : Nat
  original : Formula
  normalized : Formula
  source : Except Boundary.Reason (Option Exclusion)
  fallback : Except Boundary.Reason (Option Exclusion)

def decisions (v : Views) : List Decision :=
  let raw := v.rawPlan
  let norm := plan v.normal
  v.written.axioms.zipIdx.map fun pair =>
    ⟨pair.2, pair.1, formula pair.1, raw.inspect pair.1, norm.inspect (formula pair.1)⟩

end Views
end KoreLean.CellErratum.Source
