import KoreLean.Builtins.Equality.Singleton

namespace KoreLean.Builtin.World

open Collections

def k : KSort := .app "SortK" []
def dot : Head := ⟨"dotk",[]⟩

def worldKeys := ["IO.open","IO.tell","IO.getc","IO.read","IO.putc","IO.write",
  "IO.close","IO.time","IO.remove"]

def keys := ["FFI.free","IO.log","IO.traceTerm"] ++ worldKeys

/-- A disconnected nullary sort with no value or constructor declarations.
    A schema edge or a polymorphic constructor that might return it prevents the test. -/
def disconnected (sig : Signature) (s : KSort) : Bool :=
  match s with
  | .app n [] =>
    s != k && s != item && (sig.sorts[n]?).any (fun d =>
      d.params.isEmpty && !hookForm d.attrs && !d.hasDomainValues) &&
    (sig.axioms.flatMap subPairs).all (fun (a,b) =>
      a.ground && b.ground && a != s && b != s) &&
    sig.declarations.all fun d => !bare d.attrs "constructor" ||
      (d.result.ground && d.result != s)
  | _ => false

def unitProfile (sig : Signature) (key : String) (ts : List KSort) : Bool :=
  match ts with
  | [s] => key == "FFI.free" || (key == "IO.traceTerm" && (s == item || s == k))
  | [a,b] => key == "IO.log" && domainName? sig a == some strings.hook &&
      domainName? sig b == some strings.hook
  | _ => false

def writer (sig : Signature) : Bool :=
  sig.declarations.any fun d => d.name == dot.name && d.params.isEmpty && d.args.isEmpty && d.result == k

def libraryArity : String → Option Nat
  | "IO.time" => some 0
  | "IO.tell" | "IO.getc" | "IO.close" | "IO.remove" | "IO.traceTerm" | "FFI.free" => some 1
  | "IO.open" | "IO.read" | "IO.putc" | "IO.write" | "IO.log" => some 2
  | _ => none

def off (sig : Signature) (key : String) (ts : List KSort) (s : KSort) : Bool :=
  libraryArity key == some ts.length &&
    ((key == "FFI.free" && s != k) || (worldKeys.contains key && disconnected sig s))

/-- The empty sequence needs no hooked sort declaration. -/
def freeDecl (d : SymbolDecl) : Bool :=
  d.result == k && d.params.isEmpty && d.args.length == 1 &&
    hookName? d.attrs == some "FFI.free" && bare d.attrs "function"

def domain (sig : Signature) : Bool :=
  sig.sentences.any fun
    | .sortDecl d => (domainName? sig (.app d.name [])).isSome
    | .symbol d => freeDecl d
    | _ => false

def functionHead (sig : Signature) (h : Head) : Bool :=
  (sig.symbols[h.name]?).any fun d => bare d.attrs "function"

def extension (rs : Readings) :=
  rs.contains (declaredSort.key,"hook-carries") || rs.contains (declaredSort.key,"dedup")

def Extended (c : Choice) : Prop :=
  c declaredSort.key = "hook-carries" ∨ c declaredSort.key = "dedup"

def settled (sig : Signature) (key : String) (ts : List KSort) :=
  unitProfile sig key ts && (key != "FFI.free" || ts == [item])

theorem extended {rs : Readings} {c : Choice} (ext : ExtendsReadings c rs)
    (mode : extension rs = true) : Extended c := by
  simp only [extension,Bool.or_eq_true,List.contains_iff_mem] at mode
  exact mode.imp (ext _ _) (ext _ _)

def Frees (sig : Signature) (c : Choice) (M : Model) (z : M.Val) : Prop :=
  ∀ h t, Named sig h [t] k "FFI.free" → h.sorts = [] → functionHead sig h = true →
    (Extended c ∨ settled sig "FFI.free" [t] = true) → ∀ a, M.carrier t a → ∀ y, M.rel h [a] y ↔ z = y

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  free : domain sig = true →
    ∀ h t, Named sig h [t] k "FFI.free" → h.sorts = [] → functionHead sig h = true →
      (Extended c ∨ settled sig "FFI.free" [t] = true) → ∃ z, M.carrier k z ∧ Frees sig c M z
  empty : domain sig = true → Extended c →
    ∀ h ts s key, Named sig h ts s key → key ∈ keys → h.sorts = [] → functionHead sig h = true →
      off sig key ts s = true → ∀ xs, M.TypedArgs ts xs → ∀ z, ¬ M.rel h xs z
  unit : domain sig = true → writer sig = true →
    ∀ h ts key, Named sig h ts k key → key ∈ keys → h.sorts = [] → functionHead sig h = true →
      (Extended c ∨ settled sig key ts = true) → unitProfile sig key ts = true → ∀ xs, M.TypedArgs ts xs → ∀ z, M.rel h xs z ↔ M.rel dot [] z

theorem Laws.absent {sig : Signature} {c : Choice} {M : Model}
    (absent : ∀ {h ts s key}, Named sig h ts s key → key ∈ keys → False) :
    Laws sig c M where
  free := fun _ _ _ d => False.elim (absent d (by decide))
  empty := fun _ _ _ _ _ _ d mem => False.elim (absent d mem)
  unit := fun _ _ _ _ _ d mem => False.elim (absent d mem)

def run (u : Equality.Runtime) (c : Call) : Result :=
  if c.key ∈ keys ∧ c.op.head.sorts = [] ∧ domain u.sig = true ∧
      functionHead u.sig c.op.head = true ∧ P1.argumentsOK u.sig c.args c.op.args = true ∧
      c.args.all (·.every (P1.nodeOK u.sig [])) = true then
    if extension u.rs = true ∧ (off u.sig c.key c.op.args c.op.result && (u.sig.symbols[c.op.head.name]?).all
        (fun d => !bare d.attrs "total" && !bare d.attrs "functional")) = true then .undefined
    else if c.op.result = k ∧ writer u.sig = true ∧ unitProfile u.sig c.key c.op.args = true ∧
        (extension u.rs = true ∨ settled u.sig c.key c.op.args = true) ∧ c.args.all u.single = true then
      .value (.app dot [])
    else .unknown
  else .unknown

def plugin (cache : Equality.Cache) : Plugin :=
  ⟨fun sig choice M => Laws sig choice M ∧ Equality.Laws cache sig choice M,
    fun sig rs c => run ⟨sig,rs,cache⟩ c⟩

theorem run_sound {u : Equality.Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
    (laws : Laws u.sig choice M) (b : Equality.Basis u choice M ρ) (checked : CheckedCall u.sig c) :
    CorrectResult M ρ c (run u c) := by
  unfold run
  split
  next ok =>
    obtain ⟨mem,mono,dom,fn,profile,kids⟩ := ok
    have tuple := b.sorted.args_of_every _ _ (List.all_eq_true.mp kids) profile ρ b.typed
    split
    next no =>
      rintro ⟨z,hz⟩
      rw [Model.denotes, Model.denote, Head.subst_id] at hz
      obtain ⟨xs,den,rel⟩ := hz
      exact laws.empty dom (extended b.selected no.1) _ _ _ _ checked.symbol mem mono fn
        (Bool.and_eq_true_iff.mp no.2).1 xs (tuple xs den) z rel
    next =>
      split
      next yes =>
        obtain ⟨out,write,prof,mode,args⟩ := yes
        obtain ⟨xs,values⟩ := b.values (List.all_eq_true.mp kids) (List.all_eq_true.mp args)
        have unit := laws.unit dom write _ _ _
          (named_for checked rfl out rfl) mem mono fn (mode.imp_left (extended b.selected)) prof
        intro z
        rw [Model.denotes,Model.denote,Head.subst_id,Model.denotes,Model.app_nullary,Head.subst_id]
        exact ⟨fun ⟨ys,den,rel⟩ => (unit ys (tuple ys den) z).mp rel,
          fun rel => ⟨xs,(values xs).mpr rfl,(unit xs (tuple xs ((values xs).mpr rfl)) z).mpr rel⟩⟩
      next => exact True.intro
  next => exact True.intro

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ Equality.Laws cache sig choice M at spec
  exact run_sound spec.1 ⟨ext,spec.2,sorted,typed⟩ (CheckedCall.of_call spec.2.scalar.index ok)

end KoreLean.Builtin.World
