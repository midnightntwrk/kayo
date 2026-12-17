import KoreLean.Builtins.Equality.Ask
import KoreLean.Builtins.Collections

/-! t36, t423 (5), (6)(ii). A map whose keys no sentence decides apart
    has a value exactly where every undecided pair is apart. A lookup at
    a key the map binds has the bound value under those facts. -/

namespace KoreLean.Builtin.Equality.KeyAsk

open Collections (Value item named_for Rows liftRows Ready Valid Usable Items read read_sound
  roles? roles_sound)
open Observed Ask

structure Asked where
  sort : KSort
  left : Pat
  right : Pat

def Asked.fact (s : KSort) (a : Asked) : Pat := Ask.fact a.sort s a.left a.right

def Meets (M : Model) (ρ : Valuation M) (a : Asked) : Prop :=
  Inhabits (M.denotes ρ (.bin .conj a.sort a.left a.right))

/-- The facts that keep one key apart from each later key. -/
def apartFrom (u : Runtime) (p : Pat) : List Pat → Option (List Asked)
  | [] => some []
  | q :: qs =>
    match apartFrom u p qs with
    | none => none
    | some rest =>
      match pair u p q with
      | some same => if same.val = true then none else some rest
      | none =>
        match meet? u p q with
        | some found =>
          match u.sig.result? found.val.1 with
          | some k =>
            if u.sig.result? found.val.2 = some k then
              some (⟨k,found.val.1,found.val.2⟩ :: rest)
            else none
          | none => none
        | none => none

def apart (u : Runtime) : List Pat → Option (List Asked)
  | [] => some []
  | p :: ps =>
    match apartFrom u p ps, apart u ps with
    | some here, some rest => some (here ++ rest)
    | _, _ => none

def held (s : KSort) (v : Pat) (asks : List Asked) : Pat :=
  asks.foldl (fun acc a => .bin .conj s acc (.un .neg s (a.fact s))) v

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}

theorem same_value {p : Pat} {x y : M.Val} (hx : Value M ρ p x) (hy : Value M ρ p y) : x = y :=
  (hx y).mp ((hy y).mpr rfl)

theorem apartFrom_sound (f : Facts u choice M ρ) {value : Pat → M.Val} {p : Pat}
    (vp : Value M ρ p (value p)) :
    ∀ {qs : List Pat} {asks : List Asked}, (∀ q ∈ qs, Value M ρ q (value q)) →
      apartFrom u p qs = some asks →
      (value p ∉ qs.map value ↔ ∀ a ∈ asks, ¬ Meets M ρ a)
  | [], asks, _, ok => by
    cases Option.some.inj ok
    simp
  | q :: qs, asks, values, ok => by
    rw [apartFrom] at ok
    have vq := values q (.head _)
    split at ok
    · contradiction
    next rest tail =>
      have ih := apartFrom_sound f vp (fun x m => values x (.tail _ m)) tail
      rw [List.map_cons,List.mem_cons,not_or,ih]
      split at ok
      next same _ =>
        split at ok
        · contradiction
        next no =>
          cases Option.some.inj ok
          obtain ⟨x,y,hx,hy,eq⟩ := same.property f
          rw [same_value vp hx,same_value vq hy]
          exact and_iff_right fun e => no (eq.mpr e)
      next =>
        split at ok
        next found _ =>
          split at ok
          next k _ =>
            split at ok
            next =>
              cases Option.some.inj ok
              obtain ⟨x,y,v,w,hx,hy,hv,hw,eq⟩ := found.property f
              have meets : Meets M ρ ⟨k,found.val.1,found.val.2⟩ ↔ value p = value q := by
                rw [same_value vp hx,same_value vq hy,eq]
                exact ⟨fun ⟨z,hz⟩ => ((hv z).mp hz.1).trans ((hw z).mp hz.2).symm,
                  fun e => ⟨v,(hv v).mpr rfl,(hw v).mpr e.symm⟩⟩
              rw [List.forall_mem_cons,meets]
            next => contradiction
          next => contradiction
        next => contradiction

theorem apart_sound (f : Facts u choice M ρ) {value : Pat → M.Val} :
    ∀ {ps : List Pat} {asks : List Asked}, (∀ p ∈ ps, Value M ρ p (value p)) →
      apart u ps = some asks → ((ps.map value).Nodup ↔ ∀ a ∈ asks, ¬ Meets M ρ a)
  | [], asks, _, ok => by
    cases Option.some.inj ok
    simp
  | p :: ps, asks, values, ok => by
    rw [apart] at ok
    split at ok
    next here rest first later =>
      cases Option.some.inj ok
      rw [List.map_cons,List.nodup_cons,
        apartFrom_sound f (values p (.head _)) (fun x m => values x (.tail _ m)) first,
        apart_sound f (fun x m => values x (.tail _ m)) later]
      exact ⟨fun ⟨l,r⟩ a m => (List.mem_append.mp m).elim (l a) (r a),
        fun all => ⟨fun a m => all a (List.mem_append_left _ m),
          fun a m => all a (List.mem_append_right _ m)⟩⟩
    next => contradiction

theorem held_iff (s : KSort) (asks : List Asked) (v : Pat) (z : M.Val) :
    M.denotes ρ (held s v asks) z ↔
      M.denotes ρ v z ∧ ∀ a ∈ asks, M.carrier s z ∧ ¬ (M.carrier s z ∧ Meets M ρ a) := by
  induction asks generalizing v with
  | nil => exact ⟨fun h => ⟨h,fun _ m => False.elim (List.not_mem_nil m)⟩,And.left⟩
  | cons a asks ih =>
    rw [held,List.foldl_cons]
    refine (ih _).trans ?_
    have step : M.denotes ρ (.bin .conj s v (.un .neg s (a.fact s))) z ↔
        M.denotes ρ v z ∧ M.carrier s z ∧ ¬ (M.carrier s z ∧ Meets M ρ a) := by
      simp only [Asked.fact,Ask.fact,Model.denotes,Model.denote,Model.binary,Model.unary,
        Model.testRegion,KSort.subst_id,Meets]
    rw [step,List.forall_mem_cons,and_assoc]

def lookup (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s,t],[p,q] =>
    let accept := (Observed.reader u.cache).accept u.sig u.rs
    if t = item ∧ c.op.result = item ∧ accept q = true then
      match roles? u.sig .map s with
      | none => .unknown
      | some r =>
        match read .map r accept p with
        | none => .unknown
        | some xs =>
          match xs.find? (fun row => (pair u q row.1).any fun same => same.val),
            apart u (xs.map Prod.fst) with
          | some row, some (a :: asks) => .value (held item row.2 (a :: asks))
          | _, _ => .unknown
    else .unknown
  | _,_ => .unknown

theorem lookup_sound {c : Call} (f : Facts u choice M ρ) (laws : Collections.Laws u.sig choice M)
    (atoms : Items M ρ ((Observed.reader u.cache).accept u.sig u.rs) ((Observed.reader u.cache).compare u.sig u.rs))
    (checked : CheckedCall u.sig c) (key : c.key = "MAP.lookup") :
    CorrectResult M ρ c (lookup u c) := by
  unfold lookup
  split
  next s t p q types args =>
    dsimp only
    split
    next ok =>
      obtain ⟨sortKey,out,accepted⟩ := ok
      subst t
      cases role : roles? u.sig .map s with
      | none => exact True.intro
      | some r =>
        obtain ⟨_,sort⟩ := roles_sound role
        obtain ⟨g⟩ := laws.ops role
        subst s
        dsimp only
        cases rows : read .map r ((Observed.reader u.cache).accept u.sig u.rs) p with
        | none => exact True.intro
        | some xs =>
          dsimp only
          split
          next row a asks hit facts =>
            obtain ⟨ready,value⟩ := read_sound g.toAlgebra atoms rows
            have named := named_for checked types out key
            have keyValue : Value M ρ q (atoms.value q) := atoms.exactValue q accepted
            have listed := List.mem_of_find?_eq_some hit
            have test := List.find?_some hit
            obtain ⟨same,yes⟩ : ∃ same : {a // Pair u q row.1 a}, same.val = true := by
              cases found : pair u q row.1 with
              | none => rw [found] at test; contradiction
              | some same => rw [found] at test; exact ⟨same,test⟩
            obtain ⟨rowKey,rowValue,_⟩ := ready row listed
            obtain ⟨x,y,hx,hy,eq⟩ := same.property f
            have atKey : atoms.value q = atoms.value row.1 := by
              rw [same_value keyValue hx,same_value (atoms.exactValue _ rowKey) hy]
              exact eq.mp yes
            have bound : (atoms.value q,atoms.value row.2) ∈ liftRows atoms.value xs :=
              List.mem_map.mpr ⟨row,listed,by rw [atKey]⟩
            have keys : (liftRows atoms.value xs).map Prod.fst =
                (xs.map Prod.fst).map atoms.value := by
              simp [liftRows,List.map_map,Function.comp_def]
            have distinct := apart_sound f (value := atoms.value)
              (fun k m => by
                obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
                exact atoms.exactValue _ (ready e me).1) facts
            have valid : Valid .map (liftRows atoms.value xs) ↔
                ∀ b ∈ a :: asks, ¬ Meets M ρ b := by
              rw [← distinct,← keys]
              exact ⟨fun h => h.resolve_left (by simp),.inr⟩
            have law := fun ok : Valid .map (liftRows atoms.value xs) =>
              g.lookup rfl _ named _ ⟨atoms.ready ready,ok⟩ _ _ bound
            intro z
            rw [args]
            refine Iff.trans ?_ (held_iff item (a :: asks) row.2 z).symm
            constructor
            · intro hz
              obtain ⟨m,k,hm,hk,rel⟩ := Model.app_binary.mp hz
              rw [Head.subst_id] at rel
              obtain ⟨ok,packed⟩ := (value m).mp hm
              rw [← packed,← (keyValue k).mp hk] at rel
              have result := (law ok z).mp rel
              have inside : M.carrier item z := result ▸ atoms.typed _ rowValue
              exact ⟨(atoms.exactValue _ rowValue z).mpr result,
                fun b mb => ⟨inside,fun both => valid.mp ok b mb both.2⟩⟩
            · rintro ⟨hv,all⟩
              have ok := valid.mpr fun b mb both => (all b mb).2 ⟨(all b mb).1,both⟩
              have whole : Value M ρ p (g.pack (liftRows atoms.value xs)) :=
                fun y => (value y).trans (and_iff_right ok)
              exact (whole.binary keyValue _ z).mpr
                ((law ok z).mpr ((atoms.exactValue _ rowValue z).mp hv))
          next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def plugin (cache : Cache) : Plugin where
  spec := fun sig choice M => Collections.Laws sig choice M ∧ Observed.Laws cache sig choice M
  host := fun sig rs c => if c.key = "MAP.lookup" then lookup ⟨sig,rs,cache⟩ c else .unknown

theorem plugin_sound (cache : Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Collections.Laws sig choice M ∧ Observed.Laws cache sig choice M at spec
  have f : Facts ⟨sig,rs,cache⟩ choice M ρ := ⟨⟨ext,spec.2.basic,sorted,typed⟩,spec.2⟩
  obtain ⟨atoms⟩ := Observed.reader_sound cache sig rs choice ext M sorted
    (show (Observed.reader cache).spec sig choice M from spec.2) ρ typed
  simp only [plugin]
  split
  next key => exact lookup_sound f spec.1 atoms (CheckedCall.of_call spec.1.index ok) key
  next => exact True.intro

end KoreLean.Builtin.Equality.KeyAsk
