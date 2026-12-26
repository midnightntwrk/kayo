import KoreLean.Proofs.LibraryModel

namespace KoreLean.RangeMapModel
open Builtin LibraryModel Builtin.RangeMap
open Builtin.Collections (item Roles Rows Ready Valid Named)

def num : KSort := .app "N" []
def rm : Roles := ⟨.app "R" [],⟨"ru",[]⟩,⟨"re",[]⟩,⟨"rc",[]⟩⟩
def st : Roles := ⟨.app "S" [],⟨"su",[]⟩,⟨"se",[]⟩,⟨"sc",[]⟩⟩
def keys : Head := ⟨"keys",[]⟩
def typedElem : Head := ⟨"typedElem",[]⟩
def pick : Head := ⟨"pick",[]⟩
def sizeR : Head := ⟨"sizeR",[]⟩
def sizeS : Head := ⟨"sizeS",[]⟩
def pair : Head := ⟨"LblRangeMap'Coln'Range",[]⟩
def attrs (r : Roles) (k : String) : Attrs :=
  [CellCollection.hook k,.app ⟨"unit",[]⟩ [.app r.unit []],
    .app ⟨"element",[]⟩ [.app r.elem []],.app ⟨"concat",[]⟩ [.app r.concat []]]

def cast (s : KSort) : Formula :=
  let v : Var := ⟨"V",item,false⟩
  ⟨["R"],.bind .ex (.var "R") v (.cmp .eq item (.var "R") (.var v)
    (.app (injection s item).head [.var ⟨"X",s,false⟩])),[.app ⟨"subsort",[s,item]⟩ []]⟩

def injDecl : SymbolDecl := ⟨"inj",["From","To"],[.var "From"],.var "To",false,
  [.app ⟨"sortInjection",[]⟩ []]⟩
def rangeDecl : SymbolDecl := ⟨pair.name,[],[item,item],rangeSort,false,
  [.app ⟨"symbol'Kywd'",[]⟩ [.lit "RangeMap:Range"]]⟩

/-- The runtime recognizes elementRng as the sort's element role.
    Both spellings here use the same interval construction graph. -/
def ops : List SymbolDecl :=
  [symbol rm.unit.name [] rm.sort "RANGEMAP.unit",
   symbol rm.elem.name [rangeSort,item] rm.sort "RANGEMAP.elementRng",
   symbol typedElem.name [rangeSort,num] rm.sort "RANGEMAP.elementRng",
   symbol "element" [rangeSort,item] rm.sort "RANGEMAP.element",
   symbol rm.concat.name [rm.sort,rm.sort] rm.sort "RANGEMAP.concat",
   symbol pick.name [rm.sort] item "RANGEMAP.choice",
   symbol keys.name [rm.sort] st.sort "RANGEMAP.keys",
   symbol st.unit.name [] st.sort "SET.unit",
   symbol st.elem.name [item] st.sort "SET.element",
   symbol st.concat.name [st.sort,st.sort] st.sort "SET.concat",
   symbol sizeR.name [rm.sort] num "RANGEMAP.size",
   symbol sizeS.name [st.sort] num "SET.size"]

def ss : List Sentence :=
  [.sortDecl ⟨"SortKItem",[],false,[]⟩,.sortDecl ⟨"SortRange",[],false,[]⟩,
   .sortDecl ⟨"N",[],true,[CellCollection.hook integers.hook]⟩,
   .sortDecl ⟨"R",[],true,attrs rm "RANGEMAP.RangeMap"⟩,
   .sortDecl ⟨"S",[],true,attrs st "SET.Set"⟩,
   .symbol injDecl,.symbol rangeDecl] ++ ops.map Sentence.symbol ++ [.ax (cast num),.ax (cast rangeSort)]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app keys [.app rm.unit []],[
    (adjacency.key,"merged"),(improper.key,"empty-range-no-value"),
    (Collections.declaredSort.key,"hook-carries")],[], .auto⟩
abbrev sig := request.signature

theorem source : sig = { Signature.ofSentences ss with
    writtenStart := (sig).writtenStart, writtenCensus := (sig).writtenCensus, predicateRequires := (sig).predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss,ops]

theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]
theorem declarations : sig.declarations = injDecl :: rangeDecl :: ops := by
  rw [Signature.declarations,sentences]; rfl
theorem axioms : sig.axioms = [cast num,cast rangeSort] := by
  rw [Signature.axioms,sentences]; rfl

theorem fixture : Fixture sig where
  source := by rw [sentences,source]
  aliases := by simp [sentences,ss,ops]
  symbols := by rw [declarations]; rfl
  sorts := by
    intro d mem
    simp [sentences,ss,ops] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,.inl rfl⟩
    · exact ⟨by decide,.inl rfl⟩
    · exact ⟨by decide,.inr ⟨integers.hook,by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨"RANGEMAP.RangeMap",by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨"SET.Set",by decide,rfl⟩⟩

theorem domains {s k} (hit : domainName? sig s = some k) :
    (s = num ∧ k = integers.hook) ∨ (s = rm.sort ∧ k = "RANGEMAP.RangeMap") ∨
    (s = st.sort ∧ k = "SET.Set") := by
  obtain ⟨d,mem,rfl,hk⟩ := fixture.domain hit
  simp [sentences,ss,ops] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> try contradiction
  · exact .inl ⟨rfl,(Option.some.inj hk).symm⟩
  · exact .inr (.inl ⟨rfl,(Option.some.inj hk).symm⟩)
  · exact .inr (.inr ⟨rfl,(Option.some.inj hk).symm⟩)

def writer : String → Option Head
  | "RANGEMAP.choice" => some pick
  | "RANGEMAP.keys" => some keys
  | "RANGEMAP.size" => some sizeR
  | "SET.size" => some sizeS
  | "SET.element" => some st.elem
  | "SET.concat" => some st.concat
  | _ => none

theorem names {h ts s k} (named : Named sig h ts s k) :
    k ∈ libraryKeys ∧ (∀ g, writer k = some g → h = g) := by
  obtain ⟨d,⟨mem,len,_,eq⟩,hk⟩ := named
  simp only [declarations,ops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  all_goals
    have nil : h.sorts = [] := List.length_eq_zero_iff.mp len
    change Operation.mk h ts s = SymbolDecl.operation _ h.sorts at eq
    rw [nil] at eq
    simp only [show ∀ n a s k, hookName? (symbol n a s k).attrs = some k from fun _ _ _ _ => rfl,
      Option.some.injEq] at hk
    subst k
    refine ⟨by decide, ?_⟩
    intro g hit
    simp [writer] at hit <;> subst g <;> exact congrArg Operation.head eq

theorem rangeRole {r} (known : Known sig r) : r = rm := by
  obtain ⟨s,u,e,j⟩ := r
  rcases domains known.domain with ⟨_,bad⟩|⟨hs,_⟩|⟨_,bad⟩ <;> try contradiction
  change s = .app "R" [] at hs
  subst s
  obtain ⟨as,h,hu,he,hj⟩ := known.refs
  change Collections.attributes? sig (.app "R" []) = some as at h
  rw [source,Collections.attributes?,Signature.lookup_sort] at h
  have eq : attrs rm "RANGEMAP.RangeMap" = as := Option.some.inj h
  subst as
  have eu : rm.unit = u := Option.some.inj hu
  have ee : rm.elem = e := Option.some.inj he
  have ej : rm.concat = j := Option.some.inj hj
  subst u e j
  rfl

theorem setRole {k r} (known : Collections.Known sig k r) : k = .set ∧ r = st := by
  obtain ⟨s,u,e,j⟩ := r
  rcases domains known.domain with ⟨_,bad⟩|⟨_,bad⟩|⟨hs,hk⟩
  · cases k <;> contradiction
  · cases k <;> contradiction
  have set : k = .set := by cases k <;> first | rfl | contradiction
  change s = .app "S" [] at hs
  subst s
  obtain ⟨as,h,hu,he,hj⟩ := known.refs
  change Collections.attributes? sig (.app "S" []) = some as at h
  rw [source,Collections.attributes?,Signature.lookup_sort] at h
  have eq : attrs st "SET.Set" = as := Option.some.inj h
  subst as
  have eu : st.unit = u := Option.some.inj hu
  have ee : st.elem = e := Option.some.inj he
  have ej : st.concat = j := Option.some.inj hj
  subst u e j
  exact ⟨set,rfl⟩

theorem rangeHead_eq {c h} (mark : RangeHead sig c h) : h = pair := by
  obtain ⟨d,⟨mem,len,_,eq⟩,marked⟩ := mark
  have idMark : d.name = pair.name ∨ keywordMarks d = ["RangeMap:Range"] := by
    rcases marked with ⟨m,_⟩|⟨_,m⟩|⟨_,m⟩
    · exact .inl m
    · exact .inl m
    · exact .inr m
  simp only [declarations,ops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    try (exfalso; revert idMark; decide)
  have nil : h.sorts = [] := List.length_eq_zero_iff.mp len
  change Operation.mk h _ _ = SymbolDecl.operation _ h.sorts at eq
  rw [nil] at eq
  exact congrArg Operation.head eq

inductive V where
  | int (n : Int)
  | interval (x y : V)
  | set (xs : List (V × V))
  | map (xs : List (Span V))

noncomputable section

/-- Choose one representative per permutation class so Set iteration
    order is unobservable, including for nested K items. -/
def canonical (P : Rows V → Prop) (h : ∃ xs, P xs) : Rows V := Classical.choose h

def pack (xs : Rows V) : V := .set (canonical xs.Perm ⟨xs,.refl _⟩)

theorem pack_eq {xs ys : Rows V} : pack xs = pack ys ↔ xs.Perm ys := by
  constructor
  · intro eq
    have perm (ws : Rows V) : ws.Perm (canonical ws.Perm ⟨ws,.refl _⟩) :=
      Classical.choose_spec (show ∃ as, ws.Perm as from ⟨ws,.refl _⟩)
    have p := perm xs
    rw [V.set.inj eq] at p
    exact p.trans (perm ys).symm
  · intro perm
    have eq : xs.Perm = ys.Perm := funext fun _ =>
      propext ⟨perm.symm.trans,perm.trans⟩
    unfold pack
    simp only [eq]

def singleton (x : V) := pack [(x,x)]

def setJoin (args : List V) (z : V) : Prop :=
  ∃ xs ys, args = [pack xs,pack ys] ∧ Ready .set (fun _ => True) (xs ++ ys) ∧
    Valid .set (xs ++ ys) ∧ pack (xs ++ ys) = z

def run (xs : List (Span V)) (lo hi : Int) :=
  lo < hi ∧ ∀ i, (∃ y, Binds xs i y) ↔ lo ≤ i ∧ i < hi

def keySet (xs : List (Span V)) (z : V) :=
  (xs = [] ∧ pack [] = z) ∨
    ∃ lo hi, run xs lo hi ∧ singleton (.interval (.int lo) (.int hi)) = z

def measure (xs : List (Span V)) : Nat := by
  classical
  exact match xs with
    | [x,y] => if (x.hi = y.lo ∨ y.hi = x.lo) ∧ x.payload = y.payload then 1 else 2
    | _ => xs.length

theorem measure_count {c : Choice} (merged : c adjacency.key = "merged")
    {xs : List (Span V)} {n} (ok : Count c xs n) : measure xs = n := by
  cases ok with
  | empty | one => rfl
  | apart x y apart =>
    have ne : ¬ ((x.hi = y.lo ∨ y.hi = x.lo) ∧ x.payload = y.payload) := by
      rintro ⟨touch,same⟩
      rcases apart with ⟨l,r⟩ | diff
      · exact touch.elim l r
      · exact diff same
    exact ite_eq_right ne
  | merged _ _ touch same _ => exact ite_eq_left ⟨touch,same⟩
  | written _ _ h => rw [merged] at h; contradiction

/-- A model chooses once for each domain. This factors through permutation
    without imposing any particular order on the keys of other models. -/
def domain (xs : List (Span V)) (i : Int) := ∃ v, Binds xs i v

def selectedKey (d : Int → Prop) (z : V) : Prop :=
  ∃ h : ∃ i, d i, V.int (Classical.choose h) = z

theorem populated {xs : List (Span V)} (ok : ∀ x ∈ xs, x.lo < x.hi) (ne : xs ≠ []) :
    ∃ i, domain xs i := by
  obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil xs ne
  exact ⟨x.lo,x.payload,x,h,⟨Int.le_refl _,ok x h⟩,rfl⟩

def pickGraph (args : List V) (z : V) : Prop :=
  match args with
  | [.map xs] => selectedKey (domain xs) z
  | _ => False

def coreGraph (h : Head) (args : List V) (z : V) : Prop :=
  if h = (injection num item).head ∨ h = (injection rangeSort item).head then args = [z]
  else if h = pair then ∃ a b, args = [a,b] ∧ V.interval a b = z
  else if h = rm.unit then args = [] ∧ V.map [] = z
  else if h = rm.elem ∨ h = typedElem ∨ h = ⟨"element",[]⟩ then
    match args with
    | [.interval (.int i) (.int j),v] => if i < j then V.map [⟨i,j,v⟩] = z else False
    | _ => False
  else if h = rm.concat then
    match args with
    | [.map xs,.map ys] => (xs ++ ys).Pairwise Span.apart ∧ V.map (xs ++ ys) = z
    | _ => False
  else if h = sizeR then ∃ xs, args = [.map xs] ∧ V.int (measure xs) = z
  else if h = sizeS then ∃ xs, args = [pack xs] ∧ V.int xs.length = z
  else if h = keys then
    match args with
    | [.map xs] => keySet xs z
    | _ => False
  else if h = st.unit then args = [] ∧ pack [] = z
  else if h = st.elem then ∃ x, args = [x] ∧ singleton x = z
  else if h = st.concat then setJoin args z
  else False

def graph (h : Head) (args : List V) (z : V) : Prop :=
  if h = pick then pickGraph args z else coreGraph h args z

def carrier (s : KSort) (z : V) : Prop :=
  if s = num then ∃ i, V.int i = z
  else if s = rangeSort then ∃ a b, V.interval a b = z
  else if s = st.sort then ∃ xs, Ready .set (fun _ => True) xs ∧ Valid .set xs ∧ pack xs = z
  else True

def model : Model where
  Val := V
  carrier := carrier
  rel := graph
  token s t z := s = num ∧ ∃ i, intToken? t = some i ∧ V.int i = z
  step _ _ _ := False

def numbers : Representation integers model num where
  encode := V.int
  injective _ _ eq := V.int.inj eq
  carrier _ := Iff.rfl
  tokens _ _ _ := and_iff_right rfl

theorem profile : LibraryProfile sig model := by
  apply fixture.profile
  · intro _ _ hit
    rcases domains hit with ⟨rfl,_⟩|⟨_,bad⟩|⟨_,bad⟩ <;> first | contradiction | exact ⟨numbers⟩
  · intro _ _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · exact fun named => (names named).1

theorem pair_graph (x y z : V) : model.rel pair [x,y] z ↔ V.interval x y = z := by
  change (∃ a b, [x,y] = [a,b] ∧ V.interval a b = z) ↔ _
  simp [and_assoc]

theorem elem_graph (x z : V) : model.rel st.elem [x] z ↔ singleton x = z := by
  change (∃ a, [x] = [a] ∧ singleton a = z) ↔ _
  simp

theorem set_join (xs ys : Rows V) (rx : Ready .set (fun _ => True) xs)
    (ry : Ready .set (fun _ => True) ys) (z : V) :
    setJoin [pack xs,pack ys] z ↔ Valid .set (xs ++ ys) ∧ pack (xs ++ ys) = z := by
  constructor
  · rintro ⟨as,bs,eq,_,v,hit⟩
    have p := (pack_eq.mp (List.cons.inj eq).1).append
      (pack_eq.mp (List.cons.inj (List.cons.inj eq).2).1)
    exact ⟨v.imp_right (p.map Prod.fst).nodup_iff.mpr,(pack_eq.mpr p).trans hit⟩
  · exact fun ⟨v,hit⟩ => ⟨_,_,rfl,fun x mem =>
      (List.mem_append.mp mem).elim (rx x) (ry x),v,hit⟩

def setOps (c : Choice) : Collections.Operations sig c model .set st where
  pack := pack
  permute := fun _ _ _ _ _ perm => pack_eq.mpr perm
  unit := fun _ => and_iff_right rfl
  single := fun _ a _ => elem_graph a
  binding := fun h => nomatch h
  join := fun xs ys rx ry _ _ z => set_join xs ys rx ry z
  generated := fun _ mem => mem
  faithful := fun _ _ _ _ _ _ eq => ⟨pack_eq.mp eq,fun bad => nomatch bad⟩
  sizeWord := fun h => nomatch h
  sizeOverflow := fun h => nomatch h
  size := by
    intro h t named dom ri xs _ z
    rcases domains dom with ⟨rfl,_⟩|⟨_,bad⟩|⟨_,bad⟩ <;> try contradiction
    rw [(names named).2 sizeS rfl,Representation.unique Bytes.intCodec ri numbers]
    change (∃ ys, [pack xs] = [pack ys] ∧ V.int ys.length = z) ↔ V.int xs.length = z
    refine ⟨?_,fun e => ⟨xs,rfl,e⟩⟩
    rintro ⟨ys,eq,hit⟩
    exact (congrArg (fun n : Nat => V.int n) (pack_eq.mp (List.cons.inj eq).1).length_eq).trans hit
  member := fun _ _ named => False.elim (profile.unnamed named (by decide))
  lookup := fun h => nomatch h
  missing := fun h => nomatch h
  get := fun h => nomatch h
  outOfBounds := fun h => nomatch h

theorem cardinality (c : Choice) : Collections.More.Cardinality.Laws sig model := by
  intro s dom _ _ _ _ _ _
  rcases domains dom with ⟨_,bad⟩|⟨_,bad⟩|⟨rfl,_⟩ <;> try contradiction
  refine ⟨⟨pack,?_,?_,?_,(setOps c).size⟩⟩
  · intro h named x _
    rw [(names named).2 st.elem rfl]
    exact elem_graph x
  · intro h named xs ys ok z
    rw [(names named).2 st.concat rfl]
    have rx : Ready .set (fun _ => True) xs := fun x mem => ok.1 x (List.mem_append_left _ mem)
    have ry : Ready .set (fun _ => True) ys := fun x mem => ok.1 x (List.mem_append_right _ mem)
    exact (set_join xs ys rx ry z).trans (and_iff_right ok.2)
  · exact fun _ named => False.elim (profile.unnamed named (by decide))

theorem sets (c : Choice) : Collections.Laws sig c model where
  index := profile.index
  ints := profile.ints
  bools := profile.interprets _ (by decide)
  singletonImage := by
    intro _ _ _ dom
    rcases domains dom with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  library := by
    intro k r known
    obtain ⟨rfl,rfl⟩ := setRole known
    exact ⟨fun _ => ⟨setOps c⟩,fun _ _ h => False.elim (fixture.noCell h),
      fun _ _ _ h => False.elim (fixture.noCell h)⟩

theorem noEmptyRun {lo hi} : ¬ run [] lo hi := by
  intro r
  obtain ⟨_,_,mem,_⟩ := (r.2 lo).mpr ⟨Int.le_refl _,r.1⟩
  contradiction

theorem keySet_run {xs lo hi} (ok : run xs lo hi) (z : V) :
    keySet xs z ↔ singleton (.interval (.int lo) (.int hi)) = z := by
  constructor
  · rintro (⟨rfl,_⟩|⟨i,j,r,hit⟩)
    · exact False.elim (noEmptyRun ok)
    have same (k) := (ok.2 k).symm.trans (r.2 k)
    have a := (same lo).mp ⟨Int.le_refl _,ok.1⟩
    have b := (same i).mpr ⟨Int.le_refl _,r.1⟩
    have u := (same (hi-1)).mp (by have := ok.1; omega)
    have v := (same (j-1)).mpr (by have := r.1; omega)
    rw [show lo = i by omega,show hi = j by omega]
    exact hit
  · exact fun hit => .inr ⟨_,_,ok,hit⟩

theorem num_key {i a} (key : Key sig num model i a) : a = V.int i := by
  obtain ⟨_,r,rel⟩ := key
  rw [Representation.unique Bytes.intCodec r numbers] at rel
  exact (List.cons.inj (show [V.int i] = [a] from rel)).1.symm

theorem declaredNum : Origin sig integers num := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [source,num,domainName?,Signature.lookup_sort]; rfl
  · rw [source,num,Signature.sortOK,KSort.fold,Signature.lookup_sort]; rfl
  · rw [source,item,Signature.sortOK,KSort.fold,Signature.lookup_sort]; rfl
  · rw [source,Signature.profile?,Signature.lookup_symbol]; rfl
  · rw [subsorted,writtenCast,axioms]; rfl

theorem notAlien (i) : ¬ Alien sig model (.int i) :=
  fun alien => alien num declaredNum.1 declaredNum.below (.int i) ⟨i,rfl⟩ rfl

def rangeOps (c : Choice) (merged : c adjacency.key = "merged") (mode : c improper.key = "empty-range-no-value") :
    Operations sig num c model rm where
  pack := V.map
  interval := V.interval
  constructorGraph := by
    intro h mark a b _ _
    rw [rangeHead_eq mark]
    exact pair_graph _ _
  unit := fun _ => and_iff_right rfl
  singleton := by
    intro i j lt a b ka kb v _ z
    rw [num_key ka,num_key kb]
    change (if i < j then V.map [⟨i,j,v⟩] = z else False) ↔ _
    rw [ite_eq_left lt]; rfl
  emptyUnit := by intro h; rw [mode] at h; contradiction
  emptyMissing := by
    intro _ i j le a b ka kb v _ z
    rw [num_key ka,num_key kb]
    change ¬ (if i < j then V.map [⟨i,j,v⟩] = z else False)
    rw [ite_eq_right (Int.not_lt.mpr le)]
    exact id
  join := fun _ _ _ _ sep _ => and_iff_right sep
  overlap := fun _ _ _ _ _ clash _ rel => clash rel.1
  member := fun _ _ n => False.elim (profile.unnamed n (by decide))
  lookup := fun _ n => False.elim (profile.unnamed n (by decide))
  missing := fun _ _ n => False.elim (profile.unnamed n (by decide))
  orDefault := fun _ n => False.elim (profile.unnamed n (by decide))
  update := fun _ n => False.elim (profile.unnamed n (by decide))
  updateMissing := fun _ _ n => False.elim (profile.unnamed n (by decide))
  updateUnchanged := fun _ _ n => False.elim (profile.unnamed n (by decide))
  remove := fun _ n => False.elim (profile.unnamed n (by decide))
  findRange := fun _ _ n => False.elim (profile.unnamed n (by decide))
  findMissing := fun _ _ n => False.elim (profile.unnamed n (by decide))
  alienElement := by
    intro a b _ _ alien v z rel
    cases a <;> cases b <;> try contradiction
    exact alien.elim (notAlien _) (notAlien _)
  alienUpdate := fun _ n => False.elim (profile.unnamed n (by decide))
  alienRemove := fun _ n => False.elim (profile.unnamed n (by decide))
  alienMember := fun _ _ n => False.elim (profile.unnamed n (by decide))
  alienLookup := fun _ n => False.elim (profile.unnamed n (by decide))
  distinct := by
    intro xs ys _ _ k ne eq
    cases V.map.inj eq
    exact ne fun _ => Iff.rfl
  choiceMissing := by
    intro _ h n z
    rw [(names n).2 pick rfl]
    change ¬ selectedKey (domain []) z
    rintro ⟨⟨_,_,_,bad,_⟩,_⟩
    contradiction
  sameChoice := by
    intro h n xs ys good _ ne perm
    rw [(names n).2 pick rfl]
    have existsKey := populated (fun x m => (good.2 x m).1) ne
    have eq : domain xs = domain ys := by
      funext i
      apply propext
      constructor
      · rintro ⟨v,x,m,b⟩
        exact ⟨v,x,perm.mem_iff.mp m,b⟩
      · rintro ⟨v,x,m,b⟩
        exact ⟨v,x,perm.mem_iff.mpr m,b⟩
    refine ⟨V.int (Classical.choose existsKey),?_,?_⟩
    · intro z
      change selectedKey (domain xs) z ↔ _
      exact ⟨fun h => h.elim fun _ e => e,fun e => ⟨existsKey,e⟩⟩
    · intro z
      change selectedKey (domain ys) z ↔ _
      rw [← eq]
      exact ⟨fun h => h.elim fun _ e => e,fun e => ⟨existsKey,e⟩⟩
  boundChoice := by
    intro _ src h n xs _ _ z
    rw [(names n).2 pick rfl]
    change selectedKey (domain xs) z → _
    rintro ⟨existsKey,rfl⟩
    obtain ⟨v,hv⟩ := Classical.choose_spec existsKey
    exact ⟨_,v,hv,src,numbers,rfl⟩
  choiceKey := by
    intro _ h n xs _ k x key only z
    rw [(names n).2 pick rfl,num_key key]
    change selectedKey (domain xs) z ↔ _
    have has : ∃ i, domain xs i := ⟨k,(only k).mpr rfl⟩
    have hk := (only _).mp (Classical.choose_spec has)
    exact ⟨fun m => m.elim fun _ e => hk ▸ e,fun e => ⟨has,by rw [hk]; exact e⟩⟩
  removeOne := fun _ _ _ _ n => False.elim (profile.unnamed n (by decide))
  keysEmpty := by
    intro h t known named z
    rw [(names named).2 keys rfl,(setRole known).2]
    change keySet [] z ↔ ([] : List V) = [] ∧ pack [] = z
    constructor
    · rintro (⟨_,hit⟩|⟨_,_,r,_⟩)
      · exact ⟨rfl,hit⟩
      · exact False.elim (noEmptyRun r)
    · exact fun hit => .inl ⟨rfl,hit.2⟩
  keysRun := by
    intro _ h t known named xs _ lo hi y lt shape a b ka kb z
    rw [(names named).2 keys rfl,(setRole known).2,num_key ka,num_key kb]
    have r : run xs lo hi := by
      refine ⟨lt,fun i => ?_⟩
      change (∃ v : model.Val, Binds xs i v) ↔ _
      rcases shape with rfl|⟨_,binds⟩
      · constructor
        · rintro ⟨_,x,mem,hold,_⟩
          rw [List.mem_singleton.mp mem] at hold
          exact hold
        · exact fun hold => ⟨y,_,.head _,hold,rfl⟩
      · exact ⟨fun ⟨v,hv⟩ => ⟨((binds i v).mp hv).1,((binds i v).mp hv).2.1⟩,
          fun h => ⟨y,(binds i y).mpr ⟨h.1,h.2,rfl⟩⟩⟩
    refine (keySet_run r z).trans ⟨?_,?_⟩
    · exact fun eq => ⟨_,rfl,(elem_graph _ _).mpr eq⟩
    · rintro ⟨e,box,rel⟩
      have eq : V.interval (.int lo) (.int hi) = e := (List.cons.inj (show
        [V.interval (.int lo) (.int hi)] = [e] from box)).1
      rw [eq]
      exact (elem_graph e z).mp rel
  listEmpty := fun _ _ _ n => False.elim (profile.unnamed n (by decide))
  listOne := fun _ _ _ _ n => False.elim (profile.unnamed n (by decide))
  valuesEmpty := fun _ _ _ n => False.elim (profile.unnamed n (by decide))
  valuesOne := fun _ _ _ n => False.elim (profile.unnamed n (by decide))
  valuesTwin := fun _ _ _ n => False.elim (profile.unnamed n (by decide))
  size := by
    intro h t named dom ri xs _ n ok z
    rcases domains dom with ⟨rfl,_⟩|⟨_,bad⟩|⟨_,bad⟩ <;> try contradiction
    rw [(names named).2 sizeR rfl,Representation.unique Bytes.intCodec ri numbers]
    change (∃ ys, [V.map xs] = [V.map ys] ∧ V.int (measure ys) = z) ↔ V.int n = z
    have count := congrArg (fun i : Nat => V.int i) (measure_count merged ok)
    refine ⟨?_,fun e => ⟨xs,rfl,count.trans e⟩⟩
    rintro ⟨ys,eq,hit⟩
    cases V.map.inj (List.cons.inj eq).1
    exact count.symm.trans hit
  alienDefault := fun _ n => False.elim (profile.unnamed n (by decide))

theorem below {a b} (e : Below sig a b) : (a = num ∨ a = rangeSort) ∧ b = item := by
  induction e with
  | edge h =>
    obtain ⟨f,mem,s,t,attr,σ,_,rfl,rfl⟩ := h
    rw [axioms] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> simp [cast,Formula.conventions,simplificationAttr] at attr <;> obtain ⟨rfl,rfl⟩ := attr
    · exact ⟨.inl rfl,rfl⟩
    · exact ⟨.inr rfl,rfl⟩
  | trans _ _ l r => exact ⟨l.1,r.2⟩

theorem cast_graph {a b} (e : Below sig a b) (xs : List V) (z : V) :
    model.rel (injection a b).head xs z ↔ xs = [z] := by
  obtain ⟨h,rfl⟩ := below e
  rcases h with rfl|rfl <;> rfl

theorem cast_eq {a b x y} (e : Below sig a b) (h : model.Cast a b x y) : x = y := by
  rcases h with ⟨_,eq⟩|⟨_,rel⟩
  · exact eq
  · exact (List.cons.inj ((cast_graph e _ _).mp rel)).1

theorem injections : model.InjectionLaws sig where
  written := by
    intro a b e _
    constructor
    · intro xs ht
      match xs with
      | [x] => exact ⟨x,(cast_graph e _ _).mpr rfl⟩
      | [] => contradiction
      | _::_::_ => exact False.elim ht.2
    · intro xs _ y z hy hz
      exact (List.cons.inj (((cast_graph e _ _).mp hy).symm.trans ((cast_graph e _ _).mp hz))).1
  mono := fun _ _ e _ _ _ _ _ _ hx hy => ((cast_graph e _ _).mp hx).trans ((cast_graph e _ _).mp hy).symm
  triangle := by
    intro a b d ab bd
    rw [(below ab).2] at bd
    rcases (below bd).1 with h|h <;> contradiction
  apartCtor := by
    rintro _ _ _ _ _ _ _ ⟨⟨_,hd,mark,_⟩,_⟩
    rw [(fixture.marks hd.1).2.2.2.1] at mark
    contradiction
  overlap := by
    intro a b d ad bd _ x y z hx hy xz yz
    have xy := (cast_eq ad xz).trans (cast_eq bd yz).symm
    subst y
    have same : a = b := by
      rcases (below ad).1 with rfl|rfl <;> rcases (below bd).1 with rfl|rfl <;> try rfl
      · obtain ⟨_,rfl⟩ := hx
        obtain ⟨_,_,h⟩ := hy
        contradiction
      · obtain ⟨_,rfl⟩ := hy
        obtain ⟨_,_,h⟩ := hx
        contradiction
    subst b
    exact ⟨a,x,.inl rfl,.inl rfl,hx,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩

theorem cast_fact {s} (edge : Below sig s item) : model.Satisfies sig (cast s) := by
  intro t out σ _ ρ _ z hz
  have eq : KSort.var "R" = t := Option.some.inj out
  subst t
  let v : Var := ⟨"V",item,false⟩
  let x : Var := ⟨"X",s,false⟩
  refine ⟨ρ.elem x,trivial,hz,?_⟩
  intro y
  change model.denote σ (ρ.put v (ρ.elem x)) (.var v) y ↔
    model.denote σ (ρ.put v (ρ.elem x)) (.app (injection s item).head [.var x]) y
  have ground : s.ground = true := by rcases (below edge).1 with rfl|rfl <;> rfl
  have substHead : (injection s item).head.subst σ = (injection s item).head := by
    simp [injection,Head.subst,KSort.substList,KSort.subst_ground σ s ground,item,KSort.subst]
  rw [Model.elem_iff rfl,Model.app_unary,substHead]
  have ne : x ≠ v := by simp [x,v]
  simp only [Model.elem_iff (x := x) rfl,Valuation.put,beq_iff_eq,ne,
    ite_false,ite_true,exists_eq_left]
  refine Iff.trans ?_ (cast_graph edge [ρ.elem x] y).symm
  exact ⟨fun e => congrArg (fun a => [a]) e.symm,fun e => (List.cons.inj e).1.symm⟩

theorem emptySet : model.carrier st.sort (pack []) :=
  ⟨[],by simp [Ready],by simp [Valid],rfl⟩

theorem oneSet (x : V) : model.carrier st.sort (singleton x) :=
  ⟨[(x,x)],by simp [Ready],by simp [Valid],rfl⟩

private theorem branch {p a b : Prop} [Decidable p] (hit : if p then a else b) :
    (p ∧ a) ∨ b := by
  split at hit
  · exact .inl ⟨by assumption, hit⟩
  · exact .inr hit

private theorem resultSort {h args out} (prof : sig.profile? h = some (args,out)) :
    (ss.reverse.findSome? (Signature.pickSymbol h.name)).map
      (fun d => d.result.subst (KSort.inst d.params h.sorts)) = some out := by
  rw [source,Signature.profile?,Signature.lookup_symbol] at prof
  obtain ⟨d,found,rest⟩ := CheckedCall.bind_some prof
  obtain ⟨_,eq⟩ := CheckedCall.guard_some rest
  rw [found,Option.map_some]
  exact congrArg some (Prod.mk.inj (Option.some.inj eq)).2

theorem output {h args out z} {xs : List V} (prof : sig.profile? h = some (args,out))
    (hit : graph h xs z) : model.carrier out z := by
  have result := resultSort prof
  unfold graph at hit
  rcases branch hit with ⟨rfl,_⟩ | hit
  · rw [← show item = out from Option.some.inj result]
    trivial
  unfold coreGraph at hit
  rcases branch hit with ⟨rfl|rfl,_⟩ | hit
  · rw [← show item = out from Option.some.inj result]
    trivial
  · rw [← show item = out from Option.some.inj result]
    trivial
  rcases branch hit with ⟨rfl,a,b,_,hz⟩ | hit
  · rw [← show rangeSort = out from Option.some.inj result]
    exact ⟨a,b,hz⟩
  rcases branch hit with ⟨rfl,_⟩ | hit
  · rw [← show rm.sort = out from Option.some.inj result]
    trivial
  rcases branch hit with ⟨e,_⟩ | hit
  · rcases e with rfl|rfl|rfl <;>
      rw [← show rm.sort = out from Option.some.inj result] <;> trivial
  rcases branch hit with ⟨rfl,_⟩ | hit
  · rw [← show rm.sort = out from Option.some.inj result]
    trivial
  rcases branch hit with ⟨rfl,ys,_,hz⟩ | hit
  · rw [← show num = out from Option.some.inj result]
    exact ⟨_,hz⟩
  rcases branch hit with ⟨rfl,ys,_,hz⟩ | hit
  · rw [← show num = out from Option.some.inj result]
    exact ⟨_,hz⟩
  rcases branch hit with ⟨rfl,found⟩ | hit
  · rw [← show st.sort = out from Option.some.inj result]
    split at found
    · rcases found with ⟨_,rfl⟩|⟨_,_,_,rfl⟩
      · exact emptySet
      · exact oneSet _
    · exact False.elim found
  rcases branch hit with ⟨rfl,_,rfl⟩ | hit
  · rw [← show st.sort = out from Option.some.inj result]
    exact emptySet
  rcases branch hit with ⟨rfl,x,_,rfl⟩ | hit
  · rw [← show st.sort = out from Option.some.inj result]
    exact oneSet x
  rcases branch hit with ⟨rfl,as,bs,_,ready,valid,rfl⟩ | hit
  · rw [← show st.sort = out from Option.some.inj result]
    exact ⟨as ++ bs,ready,valid,rfl⟩
  · exact False.elim hit

theorem constructor_ok (d f) (hd : Declared sig d f) (mark : constructorTerm d = true) :
    model.Functional f := by
  obtain ⟨mem,len,_,eq⟩ := hd
  simp only [declarations,ops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  have nil : f.head.sorts = [] := List.length_eq_zero_iff.mp len
  rw [nil] at eq
  subst f
  constructor
  · intro xs ht
    match xs with
    | [a,b] => exact ⟨_,(pair_graph a b _).mpr rfl⟩
    | [] => contradiction
    | [_] => exact False.elim ht.2
    | _::_::_::_ => exact False.elim ht.2.2
  · rintro _ _ y z ⟨a,b,rfl,hy⟩ ⟨u,v,eq,hz⟩
    cases eq
    exact hy.symm.trans hz

theorem plain (f g : Operation) (cast : PlainCast sig f g) (same : f.result = g.result) :
    model.Disjoint f g := by
  obtain ⟨⟨d,⟨mem,len,_,eq⟩,scope⟩,_,a,b,e,_,_,rfl⟩ := cast
  have mark := castScope_term scope
  simp only [declarations,ops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  rw [List.length_eq_zero_iff.mp len] at eq
  subst f
  rw [(below e).2] at same
  exact absurd (show rangeSort = item from same) (by decide)

theorem sorted : model.Sorted sig where
  nonempty := by
    intro s _
    by_cases a : s = num
    · subst s; exact ⟨.int 0,0,rfl⟩
    by_cases b : s = rangeSort
    · subst s; exact ⟨.interval (.int 0) (.int 0),_,_,rfl⟩
    by_cases d : s = st.sort
    · subst s; exact ⟨_,emptySet⟩
    exact ⟨.int 0,by simp [model,carrier,a,b,d]⟩
  symbols := fun _ _ _ prof _ _ _ _ hit => output prof hit
  tokens := by rintro _ _ _ _ ⟨rfl,i,_,eq⟩; exact ⟨i,eq⟩
  steps := fun _ _ _ h => False.elim h

theorem rangeBelow : Below sig rangeSort item :=
  subsorted_below declaredNum.2.2.1 (by rw [subsorted,writtenCast,axioms]; rfl)

theorem measures : Named sig sizeR [rm.sort] num "RANGEMAP.size" ∧
    Named sig sizeS [st.sort] num "SET.size" ∧ Collections.element? sig st.sort = some st.elem := by
  refine ⟨Collections.named_sound ?_,Collections.named_sound ?_,?_⟩
  · rw [Collections.named,sentences]; rfl
  · rw [Collections.named,sentences]; rfl
  · rw [source,st,Collections.element?,Collections.attributes?,Signature.lookup_sort]; rfl

theorem declared (c : Choice) : Known sig rm ∧ Collections.Known sig .set st ∧
    RangeHead sig c pair ∧ Named sig keys [rm.sort] st.sort "RANGEMAP.keys" ∧
    Named sig ⟨"element",[]⟩ [rangeSort,item] rm.sort "RANGEMAP.element" ∧
    oneInjection sig = true ∧ Below sig num item ∧ Below sig rangeSort item := by
  refine ⟨⟨?_,⟨attrs rm "RANGEMAP.RangeMap",?_,rfl,rfl,rfl⟩,Collections.named_sound ?_,Collections.named_sound ?_,
    Collections.named_sound ?_,by decide⟩,
    ⟨?_,⟨attrs st "SET.Set",?_,rfl,rfl,rfl⟩,Collections.named_sound ?_,⟨[item],Collections.named_sound ?_⟩,
    Collections.named_sound ?_,by decide⟩,
    ⟨rangeDecl,⟨by rw [declarations]; exact .tail _ (.head _),rfl,rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,
    Collections.named_sound ?_,Collections.named_sound ?_,
    by rw [oneInjection,declarations]; rfl,declaredNum.below,rangeBelow⟩
  all_goals first
    | rw [Collections.named,sentences]; rfl
    | rw [source,rm,domainName?,Signature.lookup_sort]; rfl
    | rw [source,st,domainName?,Signature.lookup_sort]; rfl
    | rw [source,rm,Collections.attributes?,Signature.lookup_sort]; rfl
    | rw [source,st,Collections.attributes?,Signature.lookup_sort]; rfl
    | rfl

theorem typedName {h t} (n : Named sig h [rangeSort,num] t "RANGEMAP.elementRng") :
    h = typedElem := by
  obtain ⟨d,⟨mem,len,_,eq⟩,hk⟩ := n
  simp only [declarations,ops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  all_goals
    have nil : h.sorts = [] := List.length_eq_zero_iff.mp len
    change Operation.mk h _ _ = SymbolDecl.operation _ h.sorts at eq
    rw [nil] at eq
  · have bad : [rangeSort,num] = [rangeSort,item] := congrArg Operation.args eq
    contradiction
  · exact congrArg Operation.head eq

theorem typedDeclared : Named sig typedElem [rangeSort,num] rm.sort "RANGEMAP.elementRng" := by
  apply Collections.named_sound
  rw [Collections.named,sentences]; rfl

theorem hooks (c : Choice) (ext : ExtendsReadings c request.readings) :
    Backend.runtime.hooks sig c model := by
  refine profile.runtime (fixture.quiet (by rw [Fixture.inactive,sentences]; rfl)) (profile.withoutBytes (by
    intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction))
    injections (sets c) (profile.float ?_) (cardinality c) ?_ ?_ ?_ ?_
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · rw [show keySort sig = num by rw [keySort,sentences]; rfl]
    refine ⟨profile.index,profile.ints,profile.interprets _ (by decide),injections,?_,?_⟩
    · intro r known
      rw [rangeRole known]
      exact ⟨rangeOps c (ext _ _ (.head _)) (ext _ _ (.tail _ (.head _)))⟩
    · intro t _ _ _ _ h g name mark i j lt a b ka kb
      rw [typedName name,rangeHead_eq mark,num_key ka,num_key kb]
      refine ⟨_,pair_graph _ _,?_⟩
      intro v w _ _ z left right
      change (if i < j then V.map [⟨i,j,v⟩] = z else False) at left
      change (if i < j then V.map [⟨i,j,w⟩] = z else False) at right
      rw [ite_eq_left lt] at left right
      exact congrArg Span.payload (List.cons.inj (V.map.inj (left.trans right.symm))).1
  · refine ⟨profile.index,profile.texts,?_⟩
    intro _ _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction

set_option maxRecDepth 4096 in
theorem realizes : P3 standard request := by
  refine fixture.realizes (Registry.accepts_iff.mp ?_) sorted constructor_ok injections plain ?_
    hooks ?_ (fun _ _ _ h => h)
  · decide +kernel
  · intro f mem
    rw [axioms] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact cast_fact declaredNum.below
    · exact cast_fact rangeBelow
  · rw [Signature.rules,axioms]; rfl

end
end KoreLean.RangeMapModel
