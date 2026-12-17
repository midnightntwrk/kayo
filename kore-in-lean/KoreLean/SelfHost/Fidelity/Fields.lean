import KoreLean.SelfHost.PatternProof

/-! Recover fields of the concrete KORE-NATIVE input tree. These are
    projections on the image of the encoder. Their values elsewhere are
    immaterial. The public decoder checks re-encoding. -/

namespace KoreLean.SelfHost.Fidelity

/-- Only the invariants needed for the productions that forget a
    constructor or field of the in-memory syntax. Binder sorts matter
    inside attribute operands as much as in the subject itself. -/
def AppFor (good : Pat → Prop) : Pat → Prop
  | .app _ ps => ∀ p ∈ ps, good p
  | _ => False

def AttrsFor (good : Pat → Prop) (a : Attrs) : Prop := ∀ p ∈ a, AppFor good p

def SentenceFor (good : Pat → Prop) : Sentence → Prop
  | .imports _ a => AttrsFor good a
  | .sortDecl d => AttrsFor good d.attrs
  | .symbol d => AttrsFor good d.attrs
  | .aliasDecl d l r =>
    d.hooked = false ∧ AppFor good l ∧ good r ∧ AttrsFor good d.attrs
  | .ax f | .claim f => good f.body ∧ AttrsFor good f.attrs

def ModuleFor (good : Pat → Prop) (m : KModule) : Prop :=
  (∀ s ∈ m.sentences, SentenceFor good s) ∧ AttrsFor good m.attrs

def DefinitionFor (good : Pat → Prop) (d : Definition) : Prop :=
  AttrsFor good d.attrs ∧ ∀ m ∈ d.modules, ModuleFor good m

abbrev Binders (p : Pat) : Prop := p.every binderShape = true
abbrev AppOK := AppFor Binders
abbrev AttrsOK := AttrsFor Binders
abbrev SentenceOK := SentenceFor Binders
abbrev ModuleOK := ModuleFor Binders
abbrev DefinitionOK := DefinitionFor Binders

structure Shape (x : Request) : Prop where
  text : DefinitionOK x.definition
  start : x.start.every binderShape = true
  readings : Registry.Valid Registry.parameters x.readings

mutual
  def unroll : Pat → List Pat
    | .app _ ps => unrollArgs ps
    | _ => []

  def unrollArgs : List Pat → List Pat
    | [p,ps] => p :: unroll ps
    | _ => []
end

def unBinding : Pat → Pat
  | .app _ [_, .app _ [value]] => value
  | _ => default

def unId : Pat → String
  | .dv _ v => v
  | _ => ""

def unParams (p : Pat) : List String := (unroll p).map unId

def unHead : Pat → String × List String
  | .app _ [name,ns] =>
    match Part.read name with
    | .sym n => (n, unParams ns)
    | _ => default
  | _ => default

def unSort (p : Pat) : KSort :=
  match Part.read p with
  | .sort s => s
  | _ => default

def unSorts (p : Pat) : List KSort :=
  match Part.read p with
  | .sorts ss => ss
  | _ => []

def unPattern (p : Pat) : Pat := (decodePattern p).getD default

def unApp (p : Pat) : Pat :=
  match Part.read p with
  | .app h ps => .app h ps
  | _ => default

theorem map_recover {α β : Type} {P : α → Prop} (f : α → β) (g : β → α)
    (inv : ∀ x, P x → g (f x) = x) (xs : List α) (h : ∀ x ∈ xs, P x) :
    (xs.map f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.map_cons, inv a h.1, ih h.2]

theorem unroll_seq (tag : String) (ps : List Pat) : unroll (seqOf tag ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p :: unroll (seqOf tag ps) = p :: ps
    rw [ih]

theorem unId_ident (n : String) : unId (ident n) = n := rfl

theorem unParams_params (ns : List String) : unParams (params ns) = ns := by
  rw [unParams, params, unroll_seq]
  exact map_recover (P := fun _ => True) ident unId (fun n _ => unId_ident n) ns
    (fun _ _ => trivial)

theorem unHead_head (n : String) (ns : List String) :
    unHead (node "Head" [symbol n, params ns]) = (n, ns) := by
  change (match Part.read (symbol n) with
    | .sym name => (name, unParams (params ns))
    | _ => default) = (n, ns)
  rw [read_symbol, unParams_params]

theorem unSort_sort (s : KSort) : unSort (sort s) = s := by
  rw [unSort, read_sort]

theorem unSorts_sorts (ss : List KSort) :
    unSorts (seqOf "Sorts" (ss.map sort)) = ss := by
  rw [unSorts, read_sorts]

theorem unPattern_pattern (p : Pat) (ok : p.every binderShape = true) :
    unPattern (pattern p) = p := by
  rw [unPattern, decodePattern, read_pattern p ok] <;> rfl

theorem unApp_app (p : Pat) (ok : AppOK p) :
    unApp (applicationWith pattern p) = p := by
  cases p with
  | app h ps =>
    change ∀ q ∈ ps, q.every binderShape = true at ok
    rw [unApp, applicationWith, read_app h (read_patterns ps ok)]
  | _ => exact False.elim ok


/-- Normalized and verbatim inputs share the complete declaration
    grammar. Only pattern leaves and their application slots differ. -/
structure Codec where
  emit : Pat → Pat
  body : Pat → Pat
  lhs : Pat → Pat
  good : Pat → Prop
  body_ok : ∀ p, good p → body (emit p) = p
  lhs_ok : ∀ p, AppFor good p → lhs (applicationWith emit p) = p

def normal : Codec :=
  ⟨pattern, unPattern, unApp, Binders, unPattern_pattern, unApp_app⟩

end KoreLean.SelfHost.Fidelity
