import KoreLean.Builtins.Text.Tokens
import KoreLean.Proofs.ContextApart

namespace KoreLean.Builtin.Equality

/-- Build once from the selected scope and readings. Host calls then
    reuse the same head tests as the interpreter. The same ground edge test
    supplies direct injections to rewriting, equation matching and hooks. -/
structure Cache where
  one : Head → Bool
  /-- Evidence from marks and sentences, subject to the t764 comparison policy. -/
  injectiveEvidence : Head → Bool
  injectiveOn : Head → List Pat → List Pat → Bool
  separate : Head → Head → Bool
  below : KSort → KSort → Bool

def Cache.Sound (cache : Cache) (sig : Signature) (M : Model) : Prop :=
  (∀ f, Written.Profiled sig f → cache.one f.head = true → M.Functional f) ∧
  (∀ f, Written.Profiled sig f → cache.injectiveEvidence f.head = true → M.Injective f) ∧
  (∀ f g, Written.Profiled sig f → Written.Profiled sig g → f.result = g.result →
    cache.separate f.head g.head = true → M.Disjoint f g) ∧
  (∀ f, Written.Profiled sig f → ∀ ps qs, cache.injectiveOn f.head ps qs = true →
    M.InjectiveOn f ps qs) ∧
  (∀ a b, cache.below a b = true → Below sig a b)

abbrev direct := Exec.Context.directInjection

def Cache.ofContext (ctx : Exec.Context) : Cache where
  one := ctx.functional
  injectiveEvidence := ctx.injectiveEvidence
  injectiveOn := ctx.injectiveOn
  separate := ctx.separated
  below := ctx.strictlyBelow

variable {x : Request} {host : Host} {std : Standard} {w : Frame}

theorem direct_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    {op : Operation} (typed : Written.Profiled x.signature op)
    (yes : direct (Exec.Context.make x host) op.head = true) :
    w.M.Injective op :=
  Exec.Context.directInjection_sound (host := host) valid hw typed yes

/-- This discharges every head test from P1 and the source theory.
    Changing the selected signature or readings requires a fresh context. -/
theorem Cache.ofContext_sound (valid : P1.Answerable x) (hw : w.Realizes std x) :
    (Cache.ofContext (Exec.Context.make x host)).Sound x.signature w.M := by
  refine ⟨?_,?_,?_,?_,fun _ _ => Exec.Context.strictlyBelow_sound (host := host) valid⟩
  · intro f prof yes
    exact Exec.Context.functional_sound (host := host) valid hw (by rw [hw.2.1]; exact prof) yes
  · intro f prof yes
    exact Exec.Context.injectiveEvidence_sound (host := host) valid hw (by rw [hw.2.1]; exact prof) yes
  · intro f g left right same apart
    exact Exec.Context.separated_sound (host := host) valid hw (by rw [hw.2.1]; exact left)
      (by rw [hw.2.1]; exact right) same apart
  · intro f prof ps qs yes
    exact Exec.Context.injectiveOn_sound (host := host) valid hw (by rw [hw.2.1]; exact prof) yes

end KoreLean.Builtin.Equality
