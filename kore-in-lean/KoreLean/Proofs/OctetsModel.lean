import KoreLean.Proofs.LibraryModel

namespace KoreLean.OctetsModel

open Builtin Builtin.Collections Builtin.Octets LibraryModel

def num : KSort := .app "N" []
def buf : KSort := .app "B" []
def endian : KSort := .app "O" []
def ord : Head := ⟨"ord",[]⟩
def putHead : Head := ⟨"int2bytes",[]⟩
def cat : Head := ⟨"concat",[]⟩
def len : Head := ⟨"length",[]⟩
def padHead : Side → Head
  | .left => ⟨"padLeftBytes",[]⟩
  | .right => ⟨"padRightBytes",[]⟩

def ss : List Sentence :=
  [.sortDecl ⟨"N",[],true,[CellCollection.hook integers.hook]⟩,
   .sortDecl ⟨"B",[],true,[CellCollection.hook Bytes.domain.hook]⟩,
   .sortDecl ⟨"O",[],false,[]⟩,
   .symbol ⟨ord.name,[],[],endian,false,[]⟩,
   .symbol (symbol putHead.name [num,num,endian] buf "BYTES.int2bytes"),
   .symbol (symbol cat.name [buf,buf] buf "BYTES.concat"),
   .symbol (symbol len.name [buf] num "BYTES.length"),
   .symbol (symbol (padHead .left).name [buf,num,num] buf "BYTES.padLeft"),
   .symbol (symbol (padHead .right).name [buf,num,num] buf "BYTES.padRight")]

def block (side : Side) (n : String) : Pat :=
  .app (padHead side) [.app putHead [.dv num "70000",.dv num "65",.app ord []],
    .dv num n,.dv num "0"]

def payload : Pat := .app cat [block .left "76000",block .right "84000"]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app len [payload],
    [(Point.cardinality.key,"one-value"),(addedValue.key,"described"),(padLength.key,"fewest")],[], .auto⟩
abbrev sig := request.signature

theorem source : sig = { Signature.ofSentences ss with
    writtenStart := some request.start, predicateRequires := none, writtenCensus := [] } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]
  decide

theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]

theorem fixture : Fixture sig where
  source := by rw [sentences,source]
  aliases := by simp [sentences,ss]
  symbols := by rw [Signature.declarations,sentences]; rfl
  sorts := by
    intro d mem
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨by decide,.inr ⟨integers.hook,by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨Bytes.domain.hook,by decide,rfl⟩⟩
    · exact ⟨by decide,.inl rfl⟩

theorem domains {s k} (hit : domainName? sig s = some k) :
    (s = num ∧ k = integers.hook) ∨ (s = buf ∧ k = Bytes.domain.hook) := by
  obtain ⟨d,mem,rfl,hk⟩ := fixture.domain hit
  simp [sentences,ss] at mem
  rcases mem with rfl|rfl|rfl
  · exact .inl ⟨rfl,(Option.some.inj hk).symm⟩
  · exact .inr ⟨rfl,(Option.some.inj hk).symm⟩
  · contradiction

def profiles : List (String × Head × List KSort × KSort) :=
  [("BYTES.int2bytes",putHead,[num,num,endian],buf),("BYTES.concat",cat,[buf,buf],buf),
   ("BYTES.length",len,[buf],num),("BYTES.padLeft",padHead .left,[buf,num,num],buf),
   ("BYTES.padRight",padHead .right,[buf,num,num],buf)]

theorem names {h ts s k} (named : Named sig h ts s k) : (k,h,ts,s) ∈ profiles := by
  obtain ⟨d,⟨mem,len,_,eq⟩,hk⟩ := named
  simp [Signature.declarations,sentences,ss] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  all_goals
    have nil : h.sorts = [] := List.length_eq_zero_iff.mp len
    change Operation.mk h ts s = SymbolDecl.operation _ h.sorts at eq
    rw [nil] at eq
    simp only [show ∀ n a s k, hookName? (symbol n a s k).attrs = some k from fun _ _ _ _ => rfl,
      Option.some.injEq] at hk
    subst k
    simp only [SymbolDecl.operation,Operation.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    decide

inductive V where
  | int (n : Int)
  | bytes (b : ByteArray)
  | order

def carrier (s : KSort) (z : V) : Prop :=
  if s = num then ∃ n, V.int n = z
  else if s = buf then ∃ b, V.bytes b = z
  else z = .order

def padded (side : Side) (xs : List V) (z : V) : Prop :=
  ∃ b n v out, xs = [.bytes b,.int n,.int v] ∧
    Padded side (fun _ => "fewest") b n v (some out) ∧ V.bytes out = z

def graph (h : Head) (xs : List V) (z : V) : Prop :=
  if h = ord then xs = [] ∧ V.order = z
  else if h = putHead then ∃ n x, xs = [.int n,.int x,.order] ∧
    0 ≤ n ∧ V.bytes (toBytes .little n.toNat x) = z
  else if h = cat then ∃ a b, xs = [.bytes a,.bytes b] ∧ V.bytes (a ++ b) = z
  else if h = len then ∃ a, xs = [.bytes a] ∧ V.int a.size = z
  else if h = padHead .left then padded .left xs z
  else if h = padHead .right then padded .right xs z
  else False

def model : Model where
  Val := V
  carrier := carrier
  rel := graph
  token s t z := if s = num then ∃ i, intToken? t = some i ∧ V.int i = z
    else s = buf ∧ ∃ b, Bytes.decode t = some b ∧ V.bytes b = z
  step _ _ _ := False

def numbers : Representation integers model num where
  encode := V.int
  injective _ _ eq := V.int.inj eq
  carrier _ := Iff.rfl
  tokens _ _ _ := Iff.rfl

def octets : Representation Bytes.domain model buf where
  encode := V.bytes
  injective _ _ eq := V.bytes.inj eq
  carrier _ := Iff.rfl
  tokens _ _ _ := and_iff_right rfl

theorem profile : LibraryProfile sig model := by
  apply fixture.profile
  · intro _ _ hit
    rcases domains hit with ⟨rfl,_⟩|⟨_,bad⟩
    · exact ⟨numbers⟩
    · contradiction
  · intro _ _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro h ts s k named
    have mem := names named
    simp [profiles] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

theorem values : Interprets Bytes.domain sig model := by
  intro _ _ hit
  rcases domains hit with ⟨_,bad⟩|⟨rfl,_⟩
  · contradiction
  · exact ⟨octets⟩

theorem length : Bytes.lengthSpec.Law sig model := by
  rintro d ⟨h,ts,s⟩ decl key _ r ⟨a,⟨⟩⟩ xs rep z
  have got : Named sig h ts s "BYTES.length" := ⟨d,decl,key⟩
  have mem := names got
  simp [profiles] at mem
  obtain ⟨rfl,rfl,rfl⟩ := mem
  obtain ⟨_,_,ra,_,eq,_,rfl,_,rfl⟩ := rep
  cases eq
  rw [Representation.unique Bytes.codec ra octets, Representation.unique Bytes.intCodec r numbers]
  change ByteArray at a
  change graph len [.bytes a] z ↔ ∃ n : Int, n = Int.ofNat (Bytes.contents a).length ∧ V.int n = z
  simp [graph,len,ord,putHead,cat,Bytes.contents,V.bytes.injEq]

theorem concat : Bytes.concatSpec.Law sig model := by
  rintro d ⟨h,ts,s⟩ decl key _ r ⟨a,b,⟨⟩⟩ xs rep z
  have got : Named sig h ts s "BYTES.concat" := ⟨d,decl,key⟩
  have mem := names got
  simp [profiles] at mem
  obtain ⟨rfl,rfl,rfl⟩ := mem
  obtain ⟨_,_,ra,_,eq,_,rfl,_,_,rb,_,eq',_,rfl,_,rfl⟩ := rep
  cases eq
  cases eq'
  rw [Representation.unique Bytes.codec ra octets, Representation.unique Bytes.codec rb octets,
    Representation.unique Bytes.codec r octets]
  change ByteArray at a b
  change graph cat [.bytes a,.bytes b] z ↔ ∃ v, Bytes.contents v =
    Bytes.contents a ++ Bytes.contents b ∧ V.bytes v = z
  simp [graph,cat,ord,putHead,V.bytes.injEq,and_assoc]
  constructor
  · exact fun eq => ⟨_,(Bytes.concat_iff a b _).mp rfl,eq⟩
  · rintro ⟨v,eq,hz⟩
    rw [Option.some.inj ((Bytes.concat_iff a b v).mpr eq)]
    exact hz

theorem words (c : Choice) : WordLaws sig c model where
  index := profile.index
  bytes := values
  ints := profile.ints
  read := fun _ _ _ _ _ named => False.elim (profile.unnamed named (by decide))
  put := by
    intro h i j e out named _ _ _ ri rj rb n x hn k os treated
    have mem := names named
    simp [profiles] at mem
    obtain ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ := mem
    obtain ⟨⟨d,⟨decl,arity,_,op⟩,_⟩,options⟩ := treated
    simp [Signature.declarations,sentences,ss] at decl
    rcases decl with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      have nil : k.sorts = [] := List.length_eq_zero_iff.mp arity
      change Operation.mk k [] endian = SymbolDecl.operation _ k.sorts at op
      rw [nil] at op
      try have bad : ([] : List KSort) = _ :: _ := congrArg Operation.args op; contradiction
    have head : k = ord := congrArg Operation.head op
    subst k
    have little : Order.little ∈ os := by
      rcases options with ⟨_,⟨_,⟨mem,_⟩,ctor,_⟩,_⟩|⟨_,rfl⟩
      · exact False.elim (Bool.false_ne_true ((fixture.marks mem).2.2.2.1.symm.trans ctor))
      · exact .head _
    refine ⟨V.order,fun _ => and_iff_right rfl,.little,little,?_⟩
    intro bs written z
    rw [Representation.unique Bytes.codec rb octets,Representation.unique Bytes.intCodec ri numbers,
      Representation.unique Bytes.intCodec rj numbers,written.unique (writes _ _ _)]
    change graph putHead [.int n,.int x,.order] z ↔ V.bytes (toBytes .little n.toNat x) = z
    simp [graph,putHead,ord,V.int.injEq,and_assoc,hn]

theorem padding (c : Choice) (side : Side) : (pad side).Law sig c model := by
  rintro h ts s named _ r ⟨b,n,v,⟨⟩⟩ xs rep result answer z
  have shape : h = padHead side ∧ ts = [buf,num,num] ∧ s = buf := by
    have mem := names named
    cases side <;> simpa [profiles,pad,Side.key] using mem
  obtain ⟨rfl,rfl,rfl⟩ := shape
  obtain ⟨_,_,rb,_,eq,_,rfl,_,_,ri,_,eq',_,rfl,_,_,rj,_,eq'',_,rfl,_,rfl⟩ := rep
  cases eq
  cases eq'
  cases eq''
  rw [Representation.unique Bytes.codec r octets,Representation.unique Bytes.codec rb octets,
    Representation.unique Bytes.intCodec ri numbers,Representation.unique Bytes.intCodec rj numbers]
  change Padded side c b n v result at answer
  change ByteArray at b
  change graph (padHead side) [.bytes b,.int n,.int v] z ↔ ∃ y, result = some y ∧ V.bytes y = z
  have same : graph (padHead side) [.bytes b,.int n,.int v] z ↔
      ∃ y, Padded side (fun _ => "fewest") b n v (some y) ∧ V.bytes y = z := by
    cases side <;> simp [graph,padHead,ord,cat,putHead,len,padded,V.bytes.injEq,V.int.injEq,and_assoc]
  rw [same]
  cases result with
  | none =>
    exact ⟨fun ⟨_,ok,_⟩ => False.elim (answer ok.1),fun ⟨_,bad,_⟩ => nomatch bad⟩
  | some out =>
    refine ⟨?_,fun ⟨_,eq,hz⟩ => ⟨out,⟨answer.1,rfl,answer.2.2⟩,Option.some.inj eq ▸ hz⟩⟩
    rintro ⟨y,⟨_,_,m,u,hu,hm,hy⟩,hz⟩
    obtain ⟨_,_,k,w,hw,hk,ho⟩ := answer
    have count := Nat.le_antisymm
      ((hm k).mpr ((hk k).mp (Nat.le_refl _))) ((hk m).mpr ((hm m).mp (Nat.le_refl _)))
    have byte := UInt8.toNat_inj.mp (Int.ofNat_inj.mp (hu.trans hw.symm))
    rw [count,byte,← ho] at hy
    exact ⟨y,congrArg some (ByteArray.ext (Array.toList_inj.mp hy.symm)),hz⟩

theorem sorted : model.Sorted sig where
  nonempty := by
    intro s _
    by_cases a : s = num
    · subst s; exact ⟨.int 0,_,rfl⟩
    by_cases b : s = buf
    · subst s; exact ⟨.bytes ByteArray.empty,_,rfl⟩
    exact ⟨.order,by simp [model,carrier,a,b]⟩
  symbols := by
    intro h ts s prof _ xs _ z hit
    rw [source,Signature.profile?,Signature.lookup_symbol] at prof
    change graph h xs z at hit
    unfold graph at hit
    all_goals repeat' first | split at hit | contradiction
    all_goals
      subst h
      have out := (Prod.mk.inj (Option.some.inj prof)).2
      rw [← out]
    · exact hit.2.symm
    · obtain ⟨_,_,_,_,eq⟩ := hit
      exact ⟨_,eq⟩
    · obtain ⟨_,_,_,eq⟩ := hit
      exact ⟨_,eq⟩
    · obtain ⟨_,_,eq⟩ := hit
      exact ⟨_,eq⟩
    all_goals
      obtain ⟨_,_,_,_,_,_,eq⟩ := hit
      exact ⟨_,eq⟩
  tokens := by
    intro s t _ z hit
    change (if s = num then _ else _) at hit
    split at hit
    · subst s
      obtain ⟨i,_,eq⟩ := hit
      exact ⟨i,eq⟩
    · obtain ⟨rfl,b,_,eq⟩ := hit
      exact ⟨b,eq⟩
  steps := fun _ _ _ h => False.elim h

theorem flat {a b : KSort} : ¬ Below sig a b := by
  intro below
  induction below with
  | edge e =>
    obtain ⟨_,mem,_⟩ := e
    rw [Signature.axioms,sentences] at mem
    contradiction
  | trans _ _ ih _ => exact ih

theorem injections : model.InjectionLaws sig := by
  have no {a b : KSort} : ¬ Below sig a b := flat
  exact ⟨fun _ _ e => False.elim (no e),fun _ _ e => False.elim (no e),
    fun _ _ _ e => False.elim (no e),fun _ _ e => False.elim (no e),
    fun _ _ _ e => False.elim (no e)⟩

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  have active : Extent.Laws sig c model :=
    ⟨profile.bytes values length concat,words c,profile.byteOperations values (padding c)⟩
  refine profile.runtime (fixture.quiet (by rw [Fixture.inactive,sentences]; rfl)) active injections
    ⟨profile.index,profile.ints,profile.interprets _ (by decide),?_,fun _ dom => False.elim (by
      rcases domains dom with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction)⟩
    (profile.float ?_) ?_ ?_ ?_
    ⟨profile.index,profile.ints,profile.interprets _ (by decide),injections,?_,?_⟩
    ⟨profile.index,profile.texts,?_⟩
  · intro k r known
    rcases domains known.domain with ⟨_,bad⟩|⟨_,bad⟩ <;> cases k <;> contradiction
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ known
    rcases domains known.domain with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro _ _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction

theorem declared :
    Named sig putHead [num,num,endian] buf "BYTES.int2bytes" ∧
    Named sig cat [buf,buf] buf "BYTES.concat" ∧
    Named sig len [buf] num "BYTES.length" ∧
    Named sig (padHead .left) [buf,num,num] buf "BYTES.padLeft" ∧
    Named sig (padHead .right) [buf,num,num] buf "BYTES.padRight" := by
  refine ⟨named_sound ?_,named_sound ?_,named_sound ?_,named_sound ?_,named_sound ?_⟩
  all_goals rw [named,sentences]; rfl

set_option maxRecDepth 4096 in
theorem realizes : P3 standard request := by
  refine fixture.realizes (Registry.accepts_iff.mp ?_) sorted ?_ injections
    (fun _ _ ⟨_,_,_,_,e,_⟩ => False.elim (flat e)) ?_
    (fun c _ => hooks c) ?_ (fun _ _ _ h => h)
  · decide +kernel
  · rintro d f ⟨mem,arity,_,eq⟩ mark
    simp [Signature.declarations,sentences,ss] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
    rw [List.length_eq_zero_iff.mp arity] at eq
    subst f
    constructor
    · intro xs typed
      cases xs
      · exact ⟨V.order,rfl,rfl⟩
      · contradiction
    · exact fun _ _ _ _ a b => a.2.symm.trans b.2
  · intro f mem
    rw [Signature.axioms,sentences] at mem
    contradiction
  · rw [Signature.rules,Signature.axioms,sentences]; rfl

set_option maxRecDepth 4096 in
theorem measured : Extent.extent sig request.readings payload = some 160000 := by
  have n : domainName? sig num = some integers.hook := by
    rw [source,num,domainName?,Signature.lookup_sort]; rfl
  have b : domainName? sig buf = some Bytes.domain.hook := by
    rw [source,buf,domainName?,Signature.lookup_sort]; rfl
  have put : call? sig putHead [.dv num "70000",.dv num "65",.app ord []] =
      some ⟨"BYTES.int2bytes",⟨putHead,[num,num,endian],buf⟩,
        [.dv num "70000",.dv num "65",.app ord []]⟩ := by
    simp only [call?,source,Signature.profile?,Signature.result?,Signature.lookup_symbol,
      Signature.sortOK,Signature.lookup_sort,List.map_cons,List.map_nil]; rfl
  have pads (side : Side) (v : String) : call? sig (padHead side)
      [.app putHead [.dv num "70000",.dv num "65",.app ord []],.dv num v,.dv num "0"] =
      some ⟨side.key,⟨padHead side,[buf,num,num],buf⟩,
        [.app putHead [.dv num "70000",.dv num "65",.app ord []],.dv num v,.dv num "0"]⟩ := by
    cases side <;> simp only [call?,source,Signature.profile?,Signature.result?,Signature.lookup_symbol,
      Signature.sortOK,Signature.lookup_sort,List.map_cons,List.map_nil] <;> rfl
  have join : call? sig cat [block .left "76000",block .right "84000"] =
      some ⟨"BYTES.concat",⟨cat,[buf,buf],buf⟩,[block .left "76000",block .right "84000"]⟩ := by
    simp only [block,call?,source,Signature.profile?,Signature.result?,Signature.lookup_symbol,
      Signature.sortOK,Signature.lookup_sort,List.map_cons,List.map_nil]; rfl
  have big : Extent.extent sig request.readings
      (.app putHead [.dv num "70000",.dv num "65",.app ord []]) = some 70000 := by
    rw [Extent.extent,Extent.measure,put]
    simp only [ite_true,true_and,b,Extent.concat?,Extent.put?,n,orders?,order?,isConstant,isEnumerated,treat?,
      Signature.declarations,sentences,show intToken? "70000" = some 70000 from intToken?_repr 70000,
      show intToken? "65" = some 65 from intToken?_repr 65]
    rfl
  have padded (side : Side) (v : String) : Extent.extent sig request.readings (block side v) =
      Extent.pad? sig request.readings
        ⟨side.key,⟨padHead side,[buf,num,num],buf⟩,
          [.app putHead [.dv num "70000",.dv num "65",.app ord []],.dv num v,.dv num "0"]⟩
        [some 70000,none,none] := by
    rw [block,Extent.extent,Extent.measure,pads]
    rw [Extent.extents,big]
    simp only [ite_true,b,Extent.extents,Extent.extent,n]
    rfl
  rw [payload,Extent.extent,Extent.measure,join]
  simp only [ite_true,true_and,b,Extent.extents,padded,Extent.pad?,n,
    show intToken? "76000" = some 76000 from intToken?_repr 76000,
    show intToken? "84000" = some 84000 from intToken?_repr 84000,
    show intToken? "0" = some 0 from intToken?_repr 0]
  rfl

theorem active :
    (call? sig len [payload]).map (Extent.run sig request.readings) =
      some (.value (.dv num "160000")) := by
  have called : call? sig len [payload] =
      some ⟨"BYTES.length",⟨len,[buf],num⟩,[payload]⟩ := by
    simp only [payload,call?,source,Signature.profile?,Signature.result?,Signature.lookup_symbol,
      Signature.sortOK,Signature.lookup_sort,List.map_cons,List.map_nil]; rfl
  have n : domainName? sig num = some integers.hook := by
    rw [source,num,domainName?,Signature.lookup_sort]; rfl
  simp only [called,Option.map_some,Extent.run,ite_true,measured,n]
  rfl

end KoreLean.OctetsModel
