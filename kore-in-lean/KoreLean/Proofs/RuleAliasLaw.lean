import KoreLean.Proofs.RuleAliases
import KoreLean.Proofs.Diagnostic.Ends

/-! Local pointwise laws for surviving declarations. Macro substitution
    precedes the construction of a model in Alias.Written. -/

namespace KoreLean.Parser.RuleAliases
open Exec Rulings

variable {M : Model} {sig : Signature} {d : SymbolDecl} {h : Head} {t : KSort}

/-- The alias law at a set formal. A symbol's value at the empty set
    is empty, and a rewrite from the empty set is its whole sort. -/
theorem set_formal_unsatisfiable {u y : Var} (set : u.isSet = true)
    (law : M.Defines sig d (.app h [.var u,.var y]) (.bin .rewrites t (.var u) (.var y)))
    {σ : SortEnv} (ground : GroundEnv sig d.params σ) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {z : M.Val} (member : M.carrier (t.subst σ) z) : False := by
  let η := ρ.putSet u fun _ => False
  have ok : η.Sorted sig σ := by
    intro v good
    refine ⟨(sorted v good).1,?_⟩
    intro a ha
    change (if v == u then (fun _ => False) else ρ.sets v) a at ha
    split at ha
    · exact False.elim ha
    · exact (sorted v good).2 a ha
  have empty : η.sets u = fun _ => False := by
    change (if u == u then (fun _ => False) else ρ.sets u) = _
    simp
  have right : M.denote σ η (.bin .rewrites t (.var u) (.var y)) z := by
    rw [Model.denote,Model.binary]
    refine ⟨member,?_⟩
    intro bad
    rw [Model.denote,ite_eq_left set,empty] at bad
    exact False.elim bad
  obtain ⟨xs,args,_⟩ := (law σ ground η ok z).mpr right
  obtain ⟨v,_,_,bad,_⟩ := args
  rw [Model.denote,ite_eq_left set,empty] at bad
  exact bad

/-- The alias law at element formals. A direct rewrite alias applied
    to two single values denotes the rewrite between them. The use may
    be at another sort environment than the declaration's instance. -/
theorem element_formals_denote {u y : Var} {g : Head} {s : KSort} {a b : Pat}
    (element : u.isSet = false) (other : y.isSet = false) (apart : u ≠ y)
    (law : M.Defines sig d (.app h [.var u,.var y]) (.bin .rewrites t (.var u) (.var y)))
    {σ : SortEnv} (ground : GroundEnv sig d.params σ) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {v w : M.Val} (first : M.carrier (u.ty.subst σ) v) (second : M.carrier (y.ty.subst σ) w)
    {τ : SortEnv} {κ : Valuation M}
    (left : ∀ z, M.denote τ κ a z ↔ z = v) (right : ∀ z, M.denote τ κ b z ↔ z = w)
    (head : g.subst τ = h.subst σ) (result : s.subst τ = t.subst σ) :
    SameRegion (M.denote τ κ (.app g [a,b])) (M.denote τ κ (.bin .rewrites s a b)) := by
  let η := (ρ.put u v).put y w
  have atU : η.elem u = v := by
    change (if u == y then w else if u == u then v else ρ.elem u) = v
    rw [ite_eq_right (fun eq => apart (eq_of_beq eq))]
    simp
  have atY : η.elem y = w := by
    change (if y == y then w else _) = w
    simp
  have ok : η.Sorted sig σ := by
    intro x good
    refine ⟨?_,(sorted x good).2⟩
    change M.carrier (x.ty.subst σ) (if x == y then w else if x == u then v else ρ.elem x)
    split
    next eq => exact eq_of_beq eq ▸ second
    split
    next eq => exact eq_of_beq eq ▸ first
    exact (sorted x good).1
  intro z
  have defined := law σ ground η ok z
  rw [Model.app_binary] at defined ⊢
  rw [Model.denote,Model.binary,Model.unary] at defined ⊢
  simp only [Model.denote,ite_eq_right (Bool.eq_false_iff.mp element),
    ite_eq_right (Bool.eq_false_iff.mp other),atU,atY] at defined
  simp only [left,right,head,result]
  constructor
  · rintro ⟨_,_,rfl,rfl,rel⟩
    obtain ⟨member,step⟩ := defined.mp ⟨_,_,rfl,rfl,rel⟩
    exact ⟨member,fun eq => step eq⟩
  · rintro ⟨member,step⟩
    obtain ⟨_,_,rfl,rfl,rel⟩ := defined.mpr ⟨member,fun eq => step eq⟩
    exact ⟨_,_,rfl,rfl,rel⟩

def diagonalExpansion (s : KSort) (x y v : Var) : Pat :=
  .bind .ex s v (.bin .conj s (.cmp .mem v.ty s (.var x) (.var v))
    (.cmp .eq v.ty s (.var v) (.var y)))

theorem diagonal_expansion {x y v : Var} {σ : SortEnv} {ρ : Valuation M} {z : M.Val}
    (ex : x.isSet = false) (ey : y.isSet = false) (ev : v.isSet = false)
    (xv : x ≠ v) (yv : y ≠ v) (inside : M.carrier (v.ty.subst σ) (ρ.elem x)) :
    M.denote σ ρ (diagonalExpansion t x y v) z ↔
      ρ.elem x = ρ.elem y ∧ M.carrier (t.subst σ) z := by
  simp only [diagonalExpansion,Model.denote,Model.quantify,Model.binary,Model.compareRegion,
    ex,ey,ev,Bool.false_eq_true,ite_false,Valuation.put,beq_iff_eq,xv,yv,ite_true,SameRegion]
  constructor
  · rintro ⟨w,_,⟨member,k,hx,hw⟩,_,same⟩
    exact ⟨hx.symm.trans ((same k).mp hw),member⟩
  · rintro ⟨eq,member⟩
    exact ⟨_,inside,⟨member,_,rfl,rfl⟩,member,by rw [eq]; exact fun _ => Iff.rfl⟩

theorem diagonal_defines {a b v : Var} {body : Pat}
    (shape : Boundary.diagonalBody a b v t body)
    (ea : a.isSet = false) (eb : b.isSet = false)
    (typed : ∀ σ, GroundEnv sig d.params σ → sig.sortOK [] (a.ty.subst σ) = true ∧
      a.ty.subst σ = v.ty.subst σ)
    (rel : ∀ σ, GroundEnv sig d.params σ → ∀ i j z,
      M.rel (h.subst σ) [i,j] z ↔ i = j ∧ M.carrier (t.subst σ) z) :
    M.Defines sig d (.app h [.var a,.var b]) body := by
  obtain ⟨_,av,bv,ev,rfl⟩ := shape
  intro σ ground ρ sorted z
  obtain ⟨good,eq⟩ := typed σ ground
  have inside : M.carrier (v.ty.subst σ) (ρ.elem a) := eq ▸ (sorted a good).1
  change _ ↔ M.denote σ ρ (diagonalExpansion t a b v) z
  rw [Model.app_binary,diagonal_expansion ea eb ev av bv inside]
  simp only [Model.elem_iff ea,Model.elem_iff eb,rel σ ground]
  constructor
  · rintro ⟨_,_,rfl,rfl,hit⟩
    exact hit
  · exact fun hit => ⟨_,_,rfl,rfl,hit⟩

theorem diagonal_elemVars {a b v x y fresh : Var} {g : Head} {s : KSort} {body : Pat}
    (shape : Boundary.diagonalBody a b v t body)
    (ea : a.isSet = false) (eb : b.isSet = false)
    (law : M.Defines sig d (.app h [.var a,.var b]) body)
    {σ : SortEnv} (ground : GroundEnv sig d.params σ) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {τ : SortEnv} {κ : Valuation M}
    (ex : x.isSet = false) (ey : y.isSet = false) (ef : fresh.isSet = false)
    (xf : x ≠ fresh) (yf : y ≠ fresh)
    (head : g.subst τ = h.subst σ) (result : s.subst τ = t.subst σ)
    (input : fresh.ty.subst τ = v.ty.subst σ)
    (ta : a.ty.subst σ = v.ty.subst σ) (tb : b.ty.subst σ = v.ty.subst σ)
    (first : M.carrier (v.ty.subst σ) (κ.elem x)) (second : M.carrier (v.ty.subst σ) (κ.elem y)) :
    SameRegion (M.denote τ κ (.app g [.var x,.var y]))
      (M.denote τ κ (diagonalExpansion s x y fresh)) := by
  obtain ⟨ab,av,bv,ev,rfl⟩ := shape
  let η := (ρ.put a (κ.elem x)).put b (κ.elem y)
  have ok : η.Sorted sig σ := (sorted.put (by rwa [ta])).put (by rwa [tb])
  have ha : η.elem a = κ.elem x := by simp [η,Valuation.put,ab]
  have hb : η.elem b = κ.elem y := by simp [η,Valuation.put]
  intro z
  have defn : M.denote σ η (.app h [.var a,.var b]) z ↔
      M.denote σ η (diagonalExpansion t a b v) z := law σ ground η ok z
  rw [Model.app_binary,diagonal_expansion ea eb ev av bv (by rwa [ha])] at defn
  rw [Model.app_binary,diagonal_expansion ex ey ef xf yf (by rwa [input])]
  simpa only [Model.elem_iff ea,Model.elem_iff eb,Model.elem_iff ex,Model.elem_iff ey,
    head,result,ha,hb] using defn

/-- The mirrored alias, whose formals are written in the reverse
    order of its rewrite. -/
theorem reversed_formals_denote {u y : Var} {g : Head} {s : KSort} {a b : Pat}
    (element : u.isSet = false) (other : y.isSet = false) (apart : u ≠ y)
    (law : M.Defines sig d (.app h [.var u,.var y]) (.bin .rewrites t (.var y) (.var u)))
    {σ : SortEnv} (ground : GroundEnv sig d.params σ) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {v w : M.Val} (first : M.carrier (u.ty.subst σ) v) (second : M.carrier (y.ty.subst σ) w)
    {τ : SortEnv} {κ : Valuation M}
    (left : ∀ z, M.denote τ κ a z ↔ z = v) (right : ∀ z, M.denote τ κ b z ↔ z = w)
    (head : g.subst τ = h.subst σ) (result : s.subst τ = t.subst σ) :
    SameRegion (M.denote τ κ (.app g [a,b])) (M.denote τ κ (.bin .rewrites s b a)) := by
  let η := (ρ.put u v).put y w
  have atU : η.elem u = v := by
    change (if u == y then w else if u == u then v else ρ.elem u) = v
    rw [ite_eq_right (fun eq => apart (eq_of_beq eq))]
    simp
  have atY : η.elem y = w := by
    change (if y == y then w else _) = w
    simp
  have ok : η.Sorted sig σ := by
    intro x good
    refine ⟨?_,(sorted x good).2⟩
    change M.carrier (x.ty.subst σ) (if x == y then w else if x == u then v else ρ.elem x)
    split
    next eq => exact eq_of_beq eq ▸ second
    split
    next eq => exact eq_of_beq eq ▸ first
    exact (sorted x good).1
  intro z
  have defined := law σ ground η ok z
  rw [Model.app_binary] at defined ⊢
  rw [Model.denote,Model.binary,Model.unary] at defined ⊢
  simp only [Model.denote,ite_eq_right (Bool.eq_false_iff.mp element),
    ite_eq_right (Bool.eq_false_iff.mp other),atU,atY] at defined
  simp only [left,right,head,result]
  constructor
  · rintro ⟨_,_,rfl,rfl,rel⟩
    obtain ⟨member,step⟩ := defined.mp ⟨_,_,rfl,rfl,rel⟩
    exact ⟨member,fun eq => step eq⟩
  · rintro ⟨member,step⟩
    obtain ⟨_,_,rfl,rfl,rel⟩ := defined.mpr ⟨member,fun eq => step eq⟩
    exact ⟨_,_,rfl,rfl,rel⟩

/-- The same statement for a model of the written text. -/
theorem written_denotes {std : Standard} {c : Choice} {unstated : Formula → Nat}
    {u y : Var} {g : Head} {s : KSort} {a b : Pat}
    (text : ModelsText std sig c unstated M)
    (decl : Sentence.aliasDecl d (.app h [.var u,.var y]) (.bin .rewrites t (.var u) (.var y)) ∈
      sig.sentences)
    (element : u.isSet = false) (other : y.isSet = false) (apart : u ≠ y)
    {σ : SortEnv} (ground : GroundEnv sig d.params σ) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {v w : M.Val} (first : M.carrier (u.ty.subst σ) v) (second : M.carrier (y.ty.subst σ) w)
    {τ : SortEnv} {κ : Valuation M}
    (left : ∀ z, M.denote τ κ a z ↔ z = v) (right : ∀ z, M.denote τ κ b z ↔ z = w)
    (head : g.subst τ = h.subst σ) (result : s.subst τ = t.subst σ) :
    SameRegion (M.denote τ κ (.app g [a,b])) (M.denote τ κ (.bin .rewrites s a b)) :=
  element_formals_denote element other apart (text.aliases _ _ _ decl) ground sorted first second
    left right head result

mutual
  theorem forcesEmpty_sound {u : Var} (set : u.isSet = true) {σ : SortEnv} {ρ : Valuation M}
      (empty : ∀ z, ¬ρ.sets u z) (p : Pat) (forced : forcesEmpty u p = true) (z : M.Val) :
      ¬M.denote σ ρ p z := by
    intro hit
    cases p with
    | var y =>
      have same : y = u := eq_of_beq forced
      subst y
      exact empty z (by simpa [Model.denote,set] using hit)
    | bot => exact hit
    | app _ ps =>
      obtain ⟨vs,args,_⟩ := hit
      exact forcesEmptyArgs_sound set empty ps forced vs args
    | bin op _ a b =>
      cases op with
      | conj =>
        rcases Bool.or_eq_true_iff.mp forced with l|r
        · exact forcesEmpty_sound set empty a l z hit.1
        · exact forcesEmpty_sound set empty b r z hit.2
      | disj =>
        obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp forced
        exact Or.elim hit (forcesEmpty_sound set empty a l z) (forcesEmpty_sound set empty b r z)
      | _ => contradiction
    | cmp op _ _ a b =>
      cases op with
      | mem =>
        obtain ⟨v,ha,hb⟩ := hit.2
        rcases Bool.or_eq_true_iff.mp forced with l|r
        · exact forcesEmpty_sound set empty a l v ha
        · exact forcesEmpty_sound set empty b r v hb
      | eq => contradiction
    | test op _ _ a =>
      cases op with
      | ceil =>
        obtain ⟨v,ha⟩ := hit.2
        exact forcesEmpty_sound set empty a forced v ha
      | floor => contradiction
    | un op _ a =>
      cases op with
      | next =>
        obtain ⟨v,_,ha⟩ := hit
        exact forcesEmpty_sound set empty a forced v ha
      | neg => contradiction
    | _ => contradiction

  theorem forcesEmptyArgs_sound {u : Var} (set : u.isSet = true) {σ : SortEnv} {ρ : Valuation M}
      (empty : ∀ z, ¬ρ.sets u z) (ps : List Pat) (forced : forcesEmptyArgs u ps = true)
      (vs : List M.Val) : ¬M.denoteArgs σ ρ ps vs := by
    intro hit
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨v,ws,_,head,tail⟩ := hit
      rcases Bool.or_eq_true_iff.mp forced with l|r
      · exact forcesEmpty_sound set empty p l v head
      · exact forcesEmptyArgs_sound set empty ps r ws tail
end

theorem Elaborates.strict {x y : Request} (derived : Elaborates x y)
    {xs : List Pat} {rhs : Pat} {u : Var}
    (decl : Sentence.aliasDecl d (.app h xs) rhs ∈ y.signature.sentences)
    (formal : Pat.var u ∈ xs) (set : u.isSet = true) {σ : SortEnv} {ρ : Valuation M}
    (empty : ∀ z, ¬ρ.sets u z) (z : M.Val) : ¬M.denote σ ρ rhs z :=
  forcesEmpty_sound set empty rhs (declaration_strict (derived.containment decl) formal set) z

theorem set_formal_rejected {x : Request} {u y : Var} (set : u.isSet = true)
    (decl : Sentence.aliasDecl d (.app h [.var u,.var y]) (.bin .rewrites t (.var u) (.var y)) ∈
      x.signature.sentences) : elaborate x = .error ticket := by
  change _ ∈ (Signature.ofSentences ((x.definition.scope x.root).flatMap KModule.sentences)).sentences at decl
  rw [Signature.sentences_ofSentences] at decl
  obtain ⟨m,hm,mem⟩ := List.mem_flatMap.mp decl
  have entry : Sentence.aliasDecl d (.app h [.var u,.var y]) (.bin .rewrites t (.var u) (.var y)) ∈
      x.definition.modules.flatMap KModule.sentences := List.mem_flatMap.mpr
    ⟨m,(Definition.scope_sound hm).1,mem⟩
  unfold elaborate
  split
  case isFalse => rfl
  next safe =>
    simp only [protectedRules,Bool.and_eq_true,List.all_eq_true] at safe
    have ok := safe.1.1.2 _ entry
    rw [removable,show writesRewrite (.bin .rewrites t (.var u) (.var y)) = true from rfl] at ok
    have strict := declaration_strict (Bool.or_eq_true_iff.mp ok |>.resolve_right (by simp)) (.head _) set
    contradiction

theorem Elaborates.discarded_absent {x z : Request} (derived : Elaborates x z)
    {u y : Var} (set : u.isSet = true) (other : y ≠ u) :
    Sentence.aliasDecl d (.app h [.var u,.var y]) (.var y) ∉ z.signature.sentences := by
  intro decl
  have strict := declaration_strict (derived.containment decl) (.head _) set
  simp [forcesEmpty,other] at strict

/-- A pointwise rewrite alias with a set source has no model
    under any standard, at any valid instance of the alias. -/
theorem set_formal_no_model {std : Standard} {x : Request} {u y : Var} (set : u.isSet = true)
    (decl : Sentence.aliasDecl d (.app h [.var u,.var y]) (.bin .rewrites t (.var u) (.var y)) ∈
      x.signature.sentences)
    {σ : SortEnv} (ground : GroundEnv x.signature d.params σ)
    (valid : x.signature.sortOK [] (t.subst σ) = true) : ¬ P3 std x := by
  rintro ⟨M,c,unstated,_,lawful⟩
  have text := lawful.text
  obtain ⟨z,member⟩ := text.sorted.nonempty _ valid
  obtain ⟨ρ,sorted⟩ := valuation_exists text.sorted σ z
  exact set_formal_unsatisfiable set (text.aliases _ _ _ decl) ground sorted member

/-- An early structural end of the elaborated request, traced to the
    checked source. -/
theorem structural {std : Standard} (laws : Backend.runtime.Supports std) (rules : Judgments)
    {text root start : String} {rs : Readings} {x y : Request} {e : End}
    (parsed : read text root start rs = .ok (.accepted x y))
    (replay : Structural.replay (Backend.runtime.host y) y e = true) :
    (SourceRequest text root start rs x ∧ Surface.Checked text start x ∧
      P1.Answerable x ∧ Elaborates (theoryInput text x) y) ∧
    (catalogueFor Backend.runtime (Structural.standard std) rules).Holds y e :=
  have s := source parsed
  ⟨⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1⟩,Structural.replay_sound laws rules replay⟩

/-- A settled inconsistency of the elaborated request, traced to the
    checked source. -/
theorem settled {priority : Choice → Formula → Option Nat} (rules : Judgments)
    {text root start : String} {rs : Readings} {x y : Request} {ids : Reasons} {e : Exec.Evidence}
    (parsed : read text root start rs = .ok (.accepted x y))
    (ok : Exec.confirm (Structural.detector ⟨text, start⟩ (Backend.cache y) (Backend.runtime.host y))
      Backend.runtime.host y ⟨.noModel ids,e⟩ = true) :
    (SourceRequest text root start rs x ∧ Surface.Checked text start x ∧
      P1.Answerable x ∧ Elaborates (theoryInput text x) y) ∧
    (catalogueFor Backend.runtime (Structural.deployed priority) rules).Holds y (.noModel ids) :=
  have s := source parsed
  ⟨⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1⟩,(Exec.confirmed_structural_no_model priority rules ok).2⟩

end KoreLean.Parser.RuleAliases
