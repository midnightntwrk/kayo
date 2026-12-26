import KoreLean.Proofs.RuleAliases
import KoreLean.Proofs.Models.AnywhereAlgebra
import KoreLean.Proofs.Structural.FreeFacts

namespace KoreLean.RuleAliasModel
open Builtin Rulings Models

/-! Two distinct constants, with a single edge from false to true.
    The forward and reverse aliases interpret the rewrite connective
    pointwise at every sort. The identity acts on arbitrary subsets. -/

def s := sort "SortS"
def a := mark "Lbla"
def b := mark "Lblb"
def decl (n : String) : SymbolDecl := ⟨n,[],[],s,false,[]⟩
def call (n : String) (t : KSort) (args : List Pat) := Pat.app ⟨n,[t]⟩ args
def x (t : KSort) : Pat := .var ⟨"X",t,false⟩
def y (t : KSort) : Pat := .var ⟨"Y",t,false⟩
def pair (n u : String) (rhs : KSort → Pat) : Sentence :=
  let t := KSort.var u
  .aliasDecl ⟨n,[u],[t,t],t,false,[]⟩ (call n t [x t,y t]) (rhs t)
def identity : Sentence :=
  let t := KSort.var "A"
  let v := Pat.var ⟨"X",t,true⟩
  .aliasDecl ⟨"id",["A"],[t],t,false,[]⟩ (call "id" t [v]) v
def one (p : Pat) : Formula := {Models.AnywhereAlgebra.one s p with attrs := []}
def apart : Formula := ⟨[],.un .neg s (.bin .conj s a b),[]⟩
def body (p : Pat) : List Sentence :=
  [.sortDecl ⟨"SortS",[],false,[]⟩,.symbol (decl "Lbla"),.symbol (decl "Lblb"),
   pair "fwd" "A" (fun t => .bin .rewrites t (x t) (y t)),
   pair "back" "B" (fun t => call "fwd" t [y t,x t]),identity,
   .ax (one a),.ax (one b),.ax apart,.ax ⟨[],p,[]⟩]
def broken : Sentence :=
  .aliasDecl ⟨"broken",[],[s,s],s,false,[]⟩
    (.app (head "broken") [.var ⟨"U",s,true⟩,y s]) (y s)
inductive Probe where
  | discarded | direct | wrapped

def diagonal (l r : Pat) : Pat :=
  let v : Var := ⟨"Z",s,false⟩
  .bind .ex s v (.bin .conj s (.cmp .mem s s l (.var v)) (.cmp .eq s s (.var v) r))

def diag : Sentence :=
  .aliasDecl ⟨"diag",[],[s,s],s,false,[]⟩ (.app (head "diag") [x s,y s]) (diagonal (x s) (y s))

def cap : Sentence :=
  let v := Pat.var ⟨"X",s,true⟩
  .aliasDecl ⟨"cap",[],[s],s,false,[]⟩ (.app (head "cap") [v]) (.app (head "diag") [v,v])

def negative (p : Pat) : Formula := ⟨[],.un .neg s p,[]⟩

def written : Probe → List Sentence
  | .discarded => [broken]
  | .direct => [diag,.ax (negative (.app (head "diag") [.top s,.top s]))]
  | .wrapped => [diag,cap,.ax (negative (.app (head "cap") [.top s]))]

def extra : Probe → List Formula
  | .discarded => []
  | .direct | .wrapped => [negative (diagonal (.top s) (.top s))]

def instanceOf (ss : List Sentence) (start : Pat) : Request :=
  let root := "C91-ALIAS-APPLIED"
  ⟨⟨[],[⟨root,ss,[]⟩]⟩,root,start,Models.AnywhereAlgebra.defaults,[], .auto⟩

def rawFor (k : Probe) := instanceOf (body (call "back" s [b,a]) ++ written k)
  (match k with
   | .discarded => .app (head "broken") [.bot s,call "id" s [a]]
   | _ => call "id" s [a])
def rule : Rule := ⟨[],s,a,b,[],none,none⟩
def rows (k : Probe) := body rule.formula.body ++ (extra k).map Sentence.ax
def reqFor (k : Probe) :=
  {instanceOf (rows k) a with writtenCensus := Parser.RuleAliases.preserve (rawFor k)}

abbrev sig (k : Probe) := (reqFor k).signature
variable {k : Probe}

private theorem singleModule (ss : List Sentence) (n : String) :
    Signature.ofModule ⟨[],[⟨n,ss,[]⟩]⟩ n = Signature.ofSentences ss := by
  have keep (ns : List String) (seen : Std.HashSet String) (h : n ∈ seen) :
      (ns.foldl (fun s m => s.insert m) seen).contains n = true := by
    induction ns generalizing seen with
    | nil => simpa using h
    | cons m ms ih => exact ih _ (Std.HashSet.mem_insert.mpr (.inr h))
  simp [Signature.ofModule,Definition.scope,keep _ _ Std.HashSet.mem_insert_self]

theorem source : (sig k) = { Signature.ofSentences (rows k) with
    writtenStart := (sig k).writtenStart, writtenCensus := (sig k).writtenCensus, predicateRequires := (sig k).predicateRequires } := by
  dsimp only [sig,reqFor,instanceOf,Request.signature]
  rw [singleModule]

theorem sentences : (sig k).sentences = rows k := by rw [source,Signature.sentences_ofSentences]
theorem axs : (sig k).axioms = [one a,one b,apart,rule.formula] ++ extra k := by
  rw [Signature.axioms,sentences]; cases k <;> rfl
theorem decls : (sig k).declarations = [decl "Lbla",decl "Lblb"] := by
  rw [Signature.declarations,sentences]; cases k <;> rfl
theorem rules : (sig k).rules = [rule] := by rw [Signature.rules,axs]; cases k <;> rfl

def edge (t : KSort) (i j : Bool) := t = s ∧ i = false ∧ j = true
def model : Model where
  Val := Bool
  carrier _ _ := True
  rel h args z := match h.sorts,args with
    | [t],[i,j] => if h.name == "fwd" then z = i → edge t z j else z = j → edge t z i
    | _,[i] => z = i
    | _,_ => z = (h.name == "Lblb")
  token _ _ _ := False
  step := edge

theorem aliases (d l r) (m : Sentence.aliasDecl d l r ∈ (sig k).sentences) :
    model.Defines (sig k) d l r := by
  simp [sentences,rows,body,pair,identity,call] at m
  intro σ _ ρ _ z
  rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [Model.app_binary,Model.denote,Model.binary,Model.unary]
    simp [x,y,Model.denote,model,Head.subst,KSort.substList]
  · rw [Model.app_binary,Model.app_binary]
    simp [x,y,Model.denote,model,Head.subst,KSort.substList]
  · rw [Model.app_unary]
    constructor
    · rintro ⟨i,hi,eq⟩
      have zi : z = i := eq
      exact zi.symm ▸ hi
    · exact fun hz => ⟨z,hz,rfl⟩

theorem facts (f : Formula) (mem : f ∈ (sig k).axioms) (ok : asserted f = true) :
    model.Satisfies (sig k) f := by
  intro _ _ σ _ ρ _ z _
  simp only [axs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl)|more
  · refine ⟨false,trivial,trivial,fun w => ?_⟩
    simp [Model.denote,Model.denoteArgs,model,Valuation.put,a,mark,head,Head.subst]
  · refine ⟨true,trivial,trivial,fun w => ?_⟩
    simp [Model.denote,Model.denoteArgs,model,Valuation.put,b,mark,head,Head.subst]
  · refine ⟨trivial,fun ⟨ha,hb⟩ => ?_⟩
    have ea : z = false := Model.app_nullary.mp ha
    have eb : z = true := Model.app_nullary.mp hb
    exact Bool.false_ne_true (ea.symm.trans eb)
  · contradiction
  · have eq : f = negative (diagonal (.top s) (.top s)) := by cases k <;> simp [extra] at more <;> exact more
    subst f
    refine ⟨trivial,?_⟩
    rintro ⟨v,_,_,_,same⟩
    have left : false = v := (Model.elem_iff rfl).mp ((same false).mpr trivial) |>.trans
      (by simp [Valuation.put])
    have right : true = v := (Model.elem_iff rfl).mp ((same true).mpr trivial) |>.trans
      (by simp [Valuation.put])
    exact Bool.false_ne_true (left.trans right.symm)

theorem flat {u v} (e : Below (sig k) u v) : False := by
  induction e with
  | trans _ _ ih _ => exact ih
  | edge e =>
    obtain ⟨_,m,_,_,attr,_⟩ := e
    simp only [axs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl|rfl|rfl|rfl)|more <;> try contradiction
    cases k <;> simp [extra] at more
    all_goals subst_vars; contradiction

theorem absent : NoDomains (sig k) := by
  have clean {n : String} {d : SortDecl} (hit : (sig k).sorts[n]? = some d) :
      hookName? d.attrs = none ∧ d.hasDomainValues = false := by
    rw [source] at hit
    have m := (Signature.sort_origin (ss := rows k) hit).1
    simp [rows,body,pair,identity] at m
    subst d
    exact ⟨rfl,rfl⟩
  refine ⟨⟨⟨fun _ _ h => (clean h).1⟩,?_⟩,fun _ _ h => (clean h).2⟩
  intro d mem
  have m := Signature.mem_declarations.mpr mem
  simp [decls] at m
  rcases m with rfl|rfl <;> rfl

theorem index : HookIndex (sig k) := by
  intro n d hit hooked
  rw [source] at hit
  have m := (Signature.symbol_origin (ss := rows k) hit).1
  simp [rows,body,pair,identity] at m
  rcases m with (rfl|rfl)|⟨_,_,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> exact False.elim (Bool.false_ne_true hooked)

theorem plain {d} (mem : d ∈ (sig k).declarations) : d.attrs = [] ∧ d.params = [] := by
  simp [decls] at mem
  rcases mem with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem functional {d f} (pr : Declared (sig k) d f) : model.Functional f := by
  have len := pr.2.1.trans (congrArg List.length (plain pr.1).2)
  rw [pr.2.2.2,List.length_eq_zero_iff.mp len]
  have shape : d.args = [] := by
    have m := pr.1
    simp [decls] at m
    rcases m with rfl|rfl <;> rfl
  simp only [SymbolDecl.operation,shape,List.map_nil]
  constructor
  · rintro (_|_) ht
    · exact ⟨d.name == "Lblb",rfl⟩
    · contradiction
  · rintro (_|_) ht
    · exact fun _ _ (hi : _ = _) (hj : _ = _) => hi.trans hj.symm
    · contradiction

theorem algebra : Algebra.Laws (sig k) model :=
  Algebra.absent (fun _ m => by unfold lawForm; rw [(plain m).1]; rfl)

theorem attributes (c : Choice) : AttributeLaws (sig k) c model := by
  have ctor {f} (h : ConstructorAt (sig k) c f) : False := by
    obtain ⟨_,d,yes,_⟩ := h
    rw [(plain d.1).1] at yes
    contradiction
  refine ⟨fun _ _ yes => False.elim (ctor yes),algebra,
    fun _ _ pr _ => (functional pr).2,fun _ _ pr _ _ => (functional pr).1,
    fun _ _ pr _ => (functional pr).1,fun _ _ pr _ _ => functional pr,
    fun _ _ pr _ _ => functional pr,fun _ _ pr _ _ => functional pr,?_,
    fun _ _ yes => False.elim (ctor yes),fun _ yes => False.elim (ctor yes),
    fun _ _ h => False.elim (h.elim ctor (fun ⟨_,_,_,_,edge,_⟩ => flat edge)),
    fun _ yes => False.elim (ctor yes),fun _ yes => False.elim (ctor yes)⟩
  intro _ _ pr yes
  rw [(plain pr.1).1] at yes
  contradiction

theorem laws (c : Choice) : Structural.Laws (sig k) c model := by
  have off : Generation.plain (sig k) ≠ true := by rw [Generation.plain,sentences]; cases k <;> decide
  refine ⟨HookImages.absent (fun d _ => absent.impossible d),
    fun _ _ sub => False.elim (flat sub),
    fun _ _ sub => False.elim (flat sub),
    fun _ _ sub => False.elim (flat sub),?_,fun _ d => False.elim (absent.impossible d),
    fun _ _ _ _ _ d => False.elim (absent.impossible d),
    ⟨fun h => False.elim (off h),fun h => False.elim (off h),fun h => False.elim (off h)⟩,
    ⟨fun _ _ _ h => False.elim (flat h),fun _ _ h => False.elim (flat h),?_⟩,
    algebra,fun _ _ _ _ _ _ _ _ _ _ d => False.elim (absent.impossible d)⟩
  · intro _ _ _ m h
    simp [Collapse.sole,stableConstructor,(plain m).1,bare] at h
  · intro _ _ _ _ _ _ _ _ loose
    rw [Separation.looseMember,axs] at loose
    cases k <;> contradiction

theorem realizesFor (k : Probe) (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) (reqFor k) := by
  obtain ⟨c,ext,adm⟩ := Models.AnywhereAlgebra.legal.has_assignment
  have inj : model.InjectionLaws (sig k) :=
    ⟨fun _ _ e => False.elim (flat e),fun _ _ e => False.elim (flat e),
     fun _ _ _ e => False.elim (flat e),fun _ _ e => False.elim (flat e),
     fun _ _ _ e => False.elim (flat e)⟩
  let w : Frame := ⟨Structural.deployed priority,(sig k),c,model,fun _ => 50⟩
  refine ⟨model,c,fun _ => 50,ext,adm,?_,?_,?_⟩
  · exact {
      sorted := ⟨fun _ _ => ⟨false,trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
      attributes := attributes c
      sentences := fun f m yes _ => EquationOrder.of_satisfies (facts f m yes)
      aliases := aliases
      units := Units.absent (fun _ m => by rw [(plain m).1]; rfl)
      injections := inj
      builtin := Backend.runtime_preserves _ _ _ absent index inj
      extra := ⟨trivial,laws c⟩ }
  · intro t r i σ ρ _ matched _
    have m : r ∈ (sig k).rules := matched.1
    rw [rules,List.mem_singleton] at m
    subst r
    have hi : i = false := Model.app_nullary.mp matched.2.2.2.2
    have ht : t = s := matched.2.2.1.symm
    exact ⟨true,⟨ht,hi,rfl⟩,Model.app_nullary.mpr rfl⟩
  · change ∀ t i j, edge t i j → w.Transition t i j
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    let ρ : Valuation model := ⟨fun _ => false,fun _ _ => False⟩
    have matched : w.MatchAt s rule KSort.var ρ false :=
      ⟨by rw [show w.sig = (sig k) from rfl,rules]; simp,fun _ h => False.elim (List.not_mem_nil h),
       rfl,fun _ _ => ⟨trivial,fun _ _ => trivial⟩,Model.app_nullary.mpr rfl⟩
    have rhs : model.denotes ρ b true := Model.app_nullary.mpr rfl
    exact ⟨rule,KSort.var,ρ,Frame.enabled_single rules
      (Frame.applies_of_result matched ⟨true,rhs⟩),matched,rhs⟩

section
open Parser.RuleAliases P1

private def midway (k : Probe) :=
  {instanceOf (body (call "back" s [b,a]) ++ (extra k).map Sentence.ax) (call "id" s [a]) with
    writtenCensus := preserve (rawFor k)}

set_option maxHeartbeats 4000000
private theorem contains (l : List String) :
    (Std.HashSet.ofList l).contains = l.contains :=
  funext fun _ => Std.HashSet.contains_ofList

set_option maxRecDepth 4096
private theorem acyclicFor (k : Probe) (r : Request) (choice : r = rawFor k ∨ r = reqFor k) :
    acyclic r.signature.sentences = true := by
  rcases choice with rfl|rfl <;> cases k
  all_goals
    simp [acyclic,aliasDependencies,rawFor,reqFor,instanceOf,rows,extra,written,diag,cap,
      Request.signature,singleModule,body,pair,identity,broken,Signature.sentences_ofSentences]
    simp only [survivors,contains]
    rfl

private theorem valid (k : Probe) (r : Request) (choice : r = rawFor k ∨ r = reqFor k) : P1.refusal r = none := by
  have distinct : uniqueNames r.definition = true := by
    rcases choice with rfl|rfl <;> cases k <;>
      simp [uniqueNames,unique_iff,rawFor,reqFor,instanceOf,rows,extra,written,body] <;> decide +kernel
  have noCycle : survivors (dependencies r.signature) (dependencies r.signature).length = [] := by
    simpa only [acyclic,dependencies,List.isEmpty_iff] using acyclicFor k r choice
  have finite : terminating r r.signature = true := by simp [terminating,noCycle]
  simp only [refusal, definitionChecks,requestChecks,distinct,finite]
  rcases choice with rfl|rfl
  all_goals
    simp only [rawFor,reqFor,instanceOf,Request.signature,singleModule,PriorityPair.differs,
      domainOK,Signature.axioms,Signature.sentences_ofSentences,
      List.map_cons,List.map_nil,List.all_cons,List.all_nil]
    simp only [patternOK,aliasOK,namesOK]
    delta nodeOK
    simp only [Signature.sortOK,argumentsOK,Signature.result?.eq_def,Signature.profile?,
      ← Std.HashMap.isSome_getElem?_eq_contains,Signature.lookup_sort,Signature.lookup_symbol]
    cases k <;> rfl

private def removed : Probe → List Sentence
  | .discarded => [broken]
  | .direct => [diag]
  | .wrapped => [diag,cap]

private def kept (k : Probe) := body (call "back" s [b,a]) ++
  ((written k).filter fun sent => sent matches .ax _)

private theorem partition (k : Probe) :
    let ss := body (call "back" s [b,a]) ++ written k
    ss.partition (removable ss (rawFor k) (hot ss) (macros ss (rawFor k) (hot ss))) = (removed k,kept k) := by
  cases k <;> rfl

private def table (k : Probe) := macroTable (removed k)

private theorem top_direct :
    Boundary.expandMacros? (table .direct) (negative (.app (head "diag") [.top s,.top s])).body =
    some (negative (diagonal (.top s) (.top s))).body := by decide +kernel

private theorem top_wrapped :
    Boundary.expandMacros? (table .wrapped) (negative (.app (head "cap") [.top s])).body =
    some (negative (diagonal (.top s) (.top s))).body := by decide +kernel

private theorem common (k : Probe) :
    (body (call "back" s [b,a])).mapM (expandSentence (kept k) (table k)) =
      some (body (call "back" s [b,a])) := by
  cases k <;> rfl

private theorem expandNegative (k : Probe) (p q : Pat)
    (hit : Boundary.expandMacros? (table k) (negative p).body = some q) :
    expandSentence (kept k) (table k) (.ax (negative p)) = some (.ax ⟨[],q,[]⟩) := by
  change (Boundary.expandMacros? (table k) (negative p).body >>= fun r =>
    some (Sentence.ax ⟨[],r,[]⟩)) = _
  rw [hit]; rfl

private theorem mapped (k : Probe) :
    (kept k).mapM (expandSentence (kept k) (table k)) =
      some (body (call "back" s [b,a]) ++ (extra k).map Sentence.ax) := by
  conv => lhs; arg 2; unfold kept
  rw [List.mapM_append,common]
  cases k
  · rfl
  · simp only [written,List.filter_cons,List.filter_nil,diag,ite_true,Bool.false_eq_true,ite_false,
      List.mapM_cons,expandNegative _ _ _ top_direct]
    rfl
  · simp only [written,List.filter_cons,List.filter_nil,diag,cap,ite_true,Bool.false_eq_true,ite_false,
      List.mapM_cons,expandNegative _ _ _ top_wrapped]
    rfl

private theorem eliminated (k : Probe) : eliminate? (rawFor k) = some (midway k) := by
  unfold eliminate?
  rw [valid k _ (.inl rfl)]
  have part := partition k
  dsimp only [rawFor,instanceOf] at part ⊢
  rw [part]
  have map := mapped k
  unfold table at map
  simp only [map]
  cases k <;> rfl

theorem elaboratedFor (k : Probe) : elaborate (rawFor k) = .ok (reqFor k) := by
  have safe : surviving (reqFor k) = true := by
    rw [surviving,Bool.and_eq_true]
    refine ⟨acyclicFor k _ (.inr rfl),?_⟩
    rw [sentences]
    cases k <;> rfl
  have pre : protectedRules (rawFor k) = true := by
    have ac : acyclic ((rawFor k).definition.modules.flatMap KModule.sentences) = true := by
      simpa only [rawFor,instanceOf,Request.signature,singleModule,Signature.sentences_ofSentences,
        List.flatMap_cons,List.flatMap_nil,List.append_nil] using acyclicFor k _ (.inl rfl)
    simp only [protectedRules,ac,Bool.true_and]
    cases k <;> decide +kernel
  have mid : contained (midway k) = true := by cases k <;> rfl
  have steps : expandRules? (midway k) = some (reqFor k) := by cases k <;> rfl
  simp only [elaborate,pre,ite_true,elaborateModule,eliminated,mid,steps,safe,valid k _ (.inr rfl),
    Bool.not_true,Bool.false_eq_true,ite_false]

end

def raw := rawFor .discarded
def req := reqFor .discarded
theorem elaborated : Parser.RuleAliases.elaborate raw = .ok req := elaboratedFor .discarded
theorem realizes (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) req := realizesFor .discarded priority

theorem diagonal_hasModel (priority : Choice → Formula → Option Nat) :
    ∀ k : Probe, Parser.RuleAliases.elaborate (rawFor k) = .ok (reqFor k) ∧
      P1.Answerable (reqFor k) ∧ HasModel (Models (Structural.deployed priority) (reqFor k)) :=
  fun k => ⟨elaboratedFor k,(Parser.RuleAliases.accepted (elaboratedFor k)).2,realizesFor k priority⟩

theorem active :
    Parser.RuleAliases.elaborate raw = .ok req ∧
    model.denotes ⟨fun _ => false,fun _ _ => False⟩ req.start false ∧
    model.step s false true ∧ (∀ j, ¬ model.step s true j) :=
  ⟨elaborated,Model.app_nullary.mpr rfl,⟨rfl,rfl,rfl⟩,fun _ h => Bool.noConfusion h.2.1⟩

theorem discarded_hasModel (priority : Choice → Formula → Option Nat) :
    Parser.RuleAliases.elaborate raw = .ok req ∧ P1.Answerable req ∧
    P3 (Structural.deployed priority) req ∧ model.step s false true :=
  ⟨elaborated,(Parser.RuleAliases.accepted elaborated).2,realizes priority,active.2.2.1⟩

end KoreLean.RuleAliasModel
