import KoreLean.Builtins.Equality.Cache

/-! Build just the evidence needed by equality. The resulting cache is
    extensionally equal to the full one for every signature and reading.
    Neither validity nor a successful execution is assumed. -/

namespace KoreLean.Exec

/-- A context used solely for the three comparison operations. Do not
    build equations or overload rewrite candidates to query head facts. -/
private def comparisons (sig : Signature) (rs : Readings) : Facts :=
  let bodies := factBodies sig
  let clean := unopposed sig
  let mode := selected rs Point.constructorMeaning
  let edges := (sig.axioms.flatMap subPairs).eraseDups
  { functions := .ofList (bodies.filterMap writtenFunction?)
    injections := .ofList (bodies.filterMap writtenInjection?)
    apart := .ofList (bodies.filterMap writtenApart?)
    covers := []
    subsorts := edges
    direct := .ofList edges
    groundEdges := edges.all fun e => e.1.ground && e.2.ground
    uniqueCast := uniqueInjection sig
    overloads := familyIndex sig
    uncontested := uncontested sig
    rigid := clean || mode == some "no-confusion" || mode == some "constructors-for-sort"
    clean := clean
    equationTable := .mk fun _ => {}
    overloadTable := .mk fun _ => {}
    plain := declarationIndex sig }

end KoreLean.Exec

namespace KoreLean.Builtin.Equality

def prepare (sig : Signature) (rs : Readings) : Cache :=
  Cache.ofContext ⟨sig, rs, fun _ _ _ => .unknown, Exec.comparisons sig rs⟩

theorem prepare_eq (x : Request) (host : Host) :
    prepare x.signature x.readings = Cache.ofContext (Exec.Context.make x host) := by
  rfl

/-- The item keys of a large definition often compare the same pairs
    of nullary tags and injections while reading maps. -/
def indexed (sig : Signature) (rs : Readings) : Cache :=
  let ctx : Exec.Context := ⟨sig,rs,fun _ _ _ => .unknown,Exec.comparisons sig rs⟩
  let base := Cache.ofContext ctx
  if sig.symbols.size ≤ 256 then base else
    let casts := ctx.info.subsorts.map fun e => (injection e.1 e.2).head
    let heads := casts ++ sig.declarations.map fun d => (⟨d.name,[]⟩ : Head)
    let tags := sig.declarations.filterMap fun d =>
      if d.args.isEmpty && d.result == Collections.item then some (Head.mk d.name []) else none
    let keys := (tags ++ casts.filter fun h => h.sorts[1]? == some Collections.item).take 160
    let pairs := keys.flatMap fun a => keys.map fun b => (a,b)
    let one := Exec.Memo.build heads base.one
    let inj := Exec.Memo.build heads base.injectiveEvidence
    let sep := Exec.Memo.build pairs (fun p => base.separate p.1 p.2)
    { base with
      one := one.get
      injectiveEvidence := inj.get
      separate := fun a b => sep.get (a,b) }

@[csimp] theorem prepare_eq_indexed : @prepare = @indexed := by
  funext sig rs
  unfold indexed
  dsimp only
  split
  · rfl
  · simp only [Exec.Memo.get_eq]; rfl

end KoreLean.Builtin.Equality
