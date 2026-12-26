module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def defaultFuel : Nat := 4096

inductive KayoProg (σ τ ε α : Type) : Type where
  | done : Outcome (Except ε α) → KayoProg σ τ ε α
  | req : σ → (τ → KayoProg σ τ ε α) → KayoProg σ τ ε α

abbrev KayoBody := KayoProg

namespace KayoProg
variable {σ τ ε α β : Type}

def constVal (v : Outcome (Except ε α)) : KayoProg σ τ ε α := .done v

def bind (x : KayoProg σ τ ε α) (k : α → KayoProg σ τ ε β) : KayoProg σ τ ε β :=
  match x with
  | .done (.ok (.ok a)) => k a
  | .done (.ok (.error e)) => .done (.ok (.error e))
  | .done (.refused c) => .done (.refused c)
  | .done .timeout => .done .timeout
  | .req s cont => .req s (fun t => bind (cont t) k)

instance : Monad (KayoProg σ τ ε) where
  pure a := .done (.ok (.ok a))
  bind := bind

instance : KayoLift (KayoProg σ τ ε) where
  kLift
    | .ok v => .done (.ok (.ok v))
    | .refused c => .done (.refused c)
  kRefuse c := .done (.refused c)

def lift (v : Outcome α) : KayoProg σ τ ε α :=
  match v with
  | .ok a => .done (.ok (.ok a))
  | .refused c => .done (.refused c)
  | .timeout => .done .timeout

def request (s : σ) : KayoProg σ τ ε τ :=
  .req s (fun t => .done (.ok (.ok t)))

def opt : Option α → KayoProg σ τ Unit α
  | some v => .done (.ok (.ok v))
  | none => .done (.ok (.error ()))

def err : Except ε α → KayoProg σ τ ε α
  | .ok v => .done (.ok (.ok v))
  | .error e => .done (.ok (.error e))

def finish (x : KayoProg σ τ ε α) (prop : ε → α) : KayoProg σ τ Empty α :=
  match x with
  | .done (.ok (.ok a)) => .done (.ok (.ok a))
  | .done (.ok (.error e)) => .done (.ok (.ok (prop e)))
  | .done (.refused c) => .done (.refused c)
  | .done .timeout => .done .timeout
  | .req s cont => .req s (fun t => finish (cont t) prop)

def eval : KayoProg σ τ ε α → (σ → Outcome τ) → Outcome (Except ε α)
  | .done v, _ => v
  | .req s cont, f =>
    match f s with
    | .ok t => (cont t).eval f
    | .refused c => .refused c
    | .timeout => .timeout

theorem eval_constVal (v : Outcome (Except ε α)) (f : σ → Outcome τ) :
    (constVal v).eval f = v := rfl

theorem eval_pure (a : α) (f : σ → Outcome τ) :
    (pure a : KayoProg σ τ ε α).eval f = .ok (.ok a) := rfl

theorem eval_bind (x : KayoProg σ τ ε α) (k : α → KayoProg σ τ ε β) (f : σ → Outcome τ) :
    (bind x k).eval f =
      match x.eval f with
      | .ok (.ok a) => (k a).eval f
      | .ok (.error e) => .ok (.error e)
      | .refused c => .refused c
      | .timeout => .timeout := by
  induction x with
  | done v =>
    cases v with
    | ok r => cases r <;> rfl
    | refused c => rfl
    | timeout => rfl
  | req s cont ih =>
    simp only [bind, eval]
    cases f s with
    | ok t => exact ih t
    | refused c => rfl
    | timeout => rfl

theorem eval_bind_op (x : KayoProg σ τ ε α) (k : α → KayoProg σ τ ε β) (f : σ → Outcome τ) :
    (x >>= k).eval f =
      match x.eval f with
      | .ok (.ok a) => (k a).eval f
      | .ok (.error e) => .ok (.error e)
      | .refused c => .refused c
      | .timeout => .timeout :=
  eval_bind x k f

theorem eval_finish (x : KayoProg σ τ ε α) (prop : ε → α) (f : σ → Outcome τ) :
    (finish x prop).eval f =
      match x.eval f with
      | .ok (.ok a) => .ok (.ok a)
      | .ok (.error e) => .ok (.ok (prop e))
      | .refused c => .refused c
      | .timeout => .timeout := by
  induction x with
  | done v =>
    cases v with
    | ok r => cases r <;> rfl
    | refused c => rfl
    | timeout => rfl
  | req s cont ih =>
    simp only [finish, eval]
    cases f s with
    | ok t => exact ih t
    | refused c => rfl
    | timeout => rfl

theorem eval_request (s : σ) (f : σ → Outcome τ) :
    (request s : KayoProg σ τ ε τ).eval f =
      match f s with
      | .ok t => .ok (.ok t)
      | .refused c => .refused c
      | .timeout => .timeout := by
  simp only [request, eval]

theorem eval_lift (v : Outcome α) (f : σ → Outcome τ) :
    (lift v : KayoProg σ τ ε α).eval f =
      match v with
      | .ok a => .ok (.ok a)
      | .refused c => .refused c
      | .timeout => .timeout := by
  cases v <;> rfl

theorem eval_kLift (v : KayoRes α) (f : σ → Outcome τ) :
    (KayoLift.kLift v : KayoProg σ τ ε α).eval f =
      match v with
      | .ok a => .ok (.ok a)
      | .refused c => .refused c := by
  cases v <;> rfl

theorem eval_kRefuse (c : String) (f : σ → Outcome τ) :
    (KayoLift.kRefuse c : KayoProg σ τ ε α).eval f = .refused c := rfl

theorem eval_opt (o : Option α) (f : σ → Outcome τ) :
    (opt o : KayoProg σ τ Unit α).eval f =
      match o with
      | some a => .ok (.ok a)
      | none => .ok (.error ()) := by
  cases o <;> rfl

theorem eval_err (e : Except ε α) (f : σ → Outcome τ) :
    (err e : KayoProg σ τ ε α).eval f =
      match e with
      | .ok a => .ok (.ok a)
      | .error errVal => .ok (.error errVal) := by
  cases e <;> rfl

theorem eval_stable (x : KayoProg σ τ ε α) (f g : σ → Outcome τ)
    (h : Refines f g) (ne : x.eval f ≠ .timeout) : x.eval g = x.eval f := by
  induction x with
  | done v => rfl
  | req s cont ih =>
    simp only [eval] at ne ⊢
    have hs : f s ≠ .timeout := by intro ht; rw [ht] at ne; exact ne rfl
    rw [h s hs]
    cases hfs : f s with
    | ok t => rw [hfs] at ne; exact ih t ne
    | refused c => rfl
    | timeout => exact absurd hfs hs

def run (x : KayoProg σ τ Empty α) (f : σ → Outcome τ) : Outcome α :=
  match x.eval f with
  | .ok (.ok a) => .ok a
  | .ok (.error e) => nomatch e
  | .refused c => .refused c
  | .timeout => .timeout

theorem run_pure (a : α) (f : σ → Outcome τ) :
    (pure a : KayoProg σ τ Empty α).run f = .ok a := rfl

theorem run_lift (v : Outcome α) (f : σ → Outcome τ) :
    (lift v : KayoProg σ τ Empty α).run f = v := by
  cases v <;> rfl

theorem run_kLift (v : KayoRes α) (f : σ → Outcome τ) :
    (KayoLift.kLift v : KayoProg σ τ Empty α).run f =
      match v with
      | .ok a => .ok a
      | .refused c => .refused c := by
  cases v <;> rfl

theorem run_kRefuse (c : String) (f : σ → Outcome τ) :
    (KayoLift.kRefuse c : KayoProg σ τ Empty α).run f = .refused c := rfl

theorem run_request (s : σ) (f : σ → Outcome τ) :
    (request s : KayoProg σ τ Empty τ).run f = f s := by
  simp only [run, eval_request]
  cases f s <;> rfl

theorem run_bind (x : KayoProg σ τ Empty α) (k : α → KayoProg σ τ Empty β) (f : σ → Outcome τ) :
    (x >>= k).run f =
      match x.run f with
      | .ok a => (k a).run f
      | .refused c => .refused c
      | .timeout => .timeout := by
  change (bind x k).run f = _
  simp only [run, eval_bind]
  cases hx : x.eval f with
  | ok r => cases r with | ok a => rfl | error e => nomatch e
  | refused c => rfl
  | timeout => rfl

theorem run_finish (x : KayoProg σ τ ε α) (prop : ε → α) (f : σ → Outcome τ) :
    (finish x prop).run f =
      match x.eval f with
      | .ok (.ok a) => .ok a
      | .ok (.error e) => .ok (prop e)
      | .refused c => .refused c
      | .timeout => .timeout := by
  simp only [run, eval_finish]
  cases hx : x.eval f with
  | ok r => cases r <;> rfl
  | refused c => rfl
  | timeout => rfl

theorem mono (body : σ → KayoProg σ τ Empty τ) (f g : σ → Outcome τ)
    (h : Refines f g) : Refines (fun s => (body s).run f) (fun s => (body s).run g) := by
  intro s ne
  simp only [run] at *
  rw [(body s).eval_stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)]

end KayoProg

namespace KayoBody
variable {σ τ ε α β : Type}
abbrev constVal (v : Outcome (Except ε α)) : KayoBody σ τ ε α := KayoProg.constVal v
abbrev bind (x : KayoBody σ τ ε α) (k : α → KayoBody σ τ ε β) : KayoBody σ τ ε β := KayoProg.bind x k
abbrev lift (v : Outcome α) : KayoBody σ τ ε α := KayoProg.lift v
abbrev request (s : σ) : KayoBody σ τ ε τ := KayoProg.request s
abbrev opt (o : Option α) : KayoBody σ τ Unit α := KayoProg.opt o
abbrev err (e : Except ε α) : KayoBody σ τ ε α := KayoProg.err e
abbrev finish (x : KayoBody σ τ ε α) (prop : ε → α) : KayoBody σ τ Empty α := KayoProg.finish x prop
abbrev eval (x : KayoBody σ τ ε α) (f : σ → Outcome τ) : Outcome (Except ε α) := KayoProg.eval x f
abbrev run (x : KayoBody σ τ Empty α) (f : σ → Outcome τ) : Outcome α := KayoProg.run x f
abbrev mono (body : σ → KayoBody σ τ Empty τ) (f g : σ → Outcome τ) (h : Refines f g) :=
  KayoProg.mono body f g h
end KayoBody

theorem defaultFuel_ge_four : 4 ≤ defaultFuel := by decide
theorem defaultFuel_succ : ∃ k : Nat, defaultFuel = k + 1 :=
  ⟨defaultFuel - 1, by have := defaultFuel_ge_four; omega⟩
theorem defaultFuel_four : ∃ k : Nat, defaultFuel = k + 4 :=
  ⟨defaultFuel - 4, by have := defaultFuel_ge_four; omega⟩

def irMachineStepLimit : Nat := 10000
def irMachineDispatcherFuel : Nat := irMachineStepLimit + 1

namespace KayoProg
variable {σ τ ε α β : Type}

theorem run_map_ret (x : KayoProg σ τ Empty α) (f : σ → Outcome τ) (g : α → β) :
    (do let v ← x; pure (g v) : KayoProg σ τ Empty β).run f = tagOutcome g (x.run f) := by
  rw [run_bind]
  cases x.run f <;> rfl

theorem eval_request_bind (s : σ) (k : τ → KayoProg σ τ ε α) (f : σ → Outcome τ) :
    (bind (request s) k).eval f =
      match f s with
      | .ok t => (k t).eval f
      | .refused c => .refused c
      | .timeout => .timeout := by
  rw [eval_bind, eval_request]
  cases f s <;> rfl

end KayoProg
structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}

def HEX_DIGITS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "0123456789abcdef") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def PRINTABLE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure " !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HOST_INT_BITS : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (65536 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def CHUNK : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (4294967296 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def OP_AND : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def OP_OR : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def OP_XOR : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def T492 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t492-raw-non-ascii-literal") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T807 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t807-string-literal-control-character") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def FAULT_NONE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FAULT_CONTROL : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FAULT_NON_ASCII : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def T691 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t691-assoc-chain") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def DEFAULT_PRIORITY : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (50 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def OWISE_PRIORITY : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (200 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def JSON_SORT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "SortJSON") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def JSONS_SORT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "SortJSONs") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def JKEY_SORT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "SortJSONKey") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def MINT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "MINT.MInt") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def MAX_WIDTH : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (16777216 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def PRINT_WIDTH : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (16384 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def OUT_OF_RANGE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "mint-literal-out-of-range") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def READINGS_INADMISSIBLE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "unsupported:readings-inadmissible") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def SOURCE_ABSENT : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def SOURCE_GIVEN : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def SOURCE_DEFAULT : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def EMPTY_DEFINITION : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kore:empty-definition") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T409 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t409-priority-not-numeral") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T412 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t412-ill-sorted-application") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T414 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t414-duplicate-declaration") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T415 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t415-import-order") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T416 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t416-undeclared-in-scope") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T417 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t417-undeclared-use") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T418 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t418-variable-binding") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T419 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t419-alias-sentence") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T462 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t462-requested-module-absent") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T463 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t463-start-not-valid-pattern") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T481 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t481-recursive-alias") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T751 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t751-string-literal-pattern") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T815 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t815-dv-outside-domain") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def ASSOC_UNSUPPORTED : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "unsupported:assoc") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def MAX_NESTING : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (128 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def NESTING : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "unsupported:nesting") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T03 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t03-applied-rule-blocks") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T13 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t13-fn-no-equation") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T410 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t410-two-priority-attributes") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T411 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t411-rewrite-free-set-variable") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def FREE_SET : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "rewrite-free-set-variable") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T424 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t424-rewrite-owise-beside-another-priority") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T425 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t425-eq-owise-beside-another-priority") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def UNREAD_AXIOM : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "unread-axiom") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T840 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t840-axiom-denotes-empty-set") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BY_COUNT : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (4 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def BY_FUNCTIONAL : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def BY_INJECTIVE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def REP_NONE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def REP_WRITTEN : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def REP_MIRROR : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def MAX_SORT_INSTANCES : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (256 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def HELD_BACK : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "held-back") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def EQUATED_CTOR : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "equated-constructor") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def START_MARK : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "!") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def FRESH_MARK : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "?") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def SORT_BOUND : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (512 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def STRING : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "STRING.String") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BYTES : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BYTES.Bytes") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def TEXT_INT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "INT.Int") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def TEXT_BOOL : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BOOL.Bool") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def MAX_CODE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1114111 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FLOAT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "FLOAT.Float") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def ROOT_LIMIT : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (131072 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def LITERAL_CHARS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "0123456789.+-eEfFdDpPxXNaIinty") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def FORM_BOTH : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FORM_PRODUCTIONS : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FORM_PROSE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def EXPONENT_LIMIT : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (100000 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def RESULT_BITS : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (16777216 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def WRITTEN_OUT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#written") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def PINNED_FLOATS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#pinned-floats") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BYTES_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (65536 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def BYTES_INT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "INT.Int") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BYTES_STR : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "STRING.String") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BYTES_SORT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BYTES.Bytes") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def ENDIANNESS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BYTES.Endianness") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def SIGNEDNESS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BYTES.Signedness") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def INT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "INT.Int") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BOOL : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BOOL.Bool") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def SORT_K : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "SortK") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T206 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t206-collection-order-choice") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T356 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t356-list-off-range") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T799 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t799-list-fill-negative-length") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def MAX_MADE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2000 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def NEEDS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#needs") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def KEYS_ASKED : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#keys-asked") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def WIDE_LE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def WIDE_BE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def WORD_RANGE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "list-mint-variants-off-range") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def SIGNEDNESS_POINT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "bytes-mint-argument-signedness") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def DIVISION : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "mint-division-by-zero") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def INTS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "INT.Int") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BOOLS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BOOL.Bool") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def OCTETS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "BYTES.Bytes") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def NONE_CP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def WRITTEN : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FOREIGN : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def LOOSE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def UNRULED : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (3 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def T778 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t778-ffi-hooks-ffitype") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def K_SORT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "SortK") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def SORT_KITEM : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "SortKItem") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def KVAR : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "KVAR.KVar") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T764 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t764-array-sort") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def UNNAMED : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#unnamed") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HELD : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#held") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def AS_WRITTEN : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#written") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def LONE_BY_CTOR : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t396-ctor-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def LONE_BY_MARK : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t801-injective-function-symbol") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BRANCH_VOID : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "branch-void") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def PLACE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "R") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def STEP_FUEL : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1000 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def MAX_FUEL : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (4000440 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def MAX_STATES : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2000 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def PROBING : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#probing") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def UNORDERED : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "equations-unordered") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def UNDECIDED_MATCH : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "undecided-match") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def WITNESS_BOUND : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (6 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def T396 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t396-ctor-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def POINT_LEFT : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (0 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def POINT_CITED : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def POINT_SILENT : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (2 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def T423 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t423-unstated-fact-conditional-end (7)") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_T340 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t340-hook-eq-values") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_T836 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t836-written-facts-no-denotation") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_T465 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t465-total-with-function") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_T405 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t405-hook-attribute") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_T34 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t34-collection-values") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_T207 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t207-hook-result-sort") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_LIST_OFF_RANGE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t356-list-off-range") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HK_VALUATION_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (96 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def HK_AXIOM_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (64 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def HK_TEXT_BUDGET : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (900 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def HK_OFF_RANGE_ENTRY : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t356-list-off-range (1)") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_T836 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t836-written-facts-no-denotation") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_T396 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t396-ctor-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_T493 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t493-injective-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_T210 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t210-eq-several-owise") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_T465 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t465-total-with-function") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_T244 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t244-eq-many-valued-no-functional") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_FUEL : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (400 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def RF_NODE_BOUND : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1024 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def RF_TERM_BOUND : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (24 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def RF_T842 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t842-carrier-bound-nomodel") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def RF_T710 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t710-ctor-terms-finite") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T02 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t02-step-successors") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T35 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t35-set-concat-overlap") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T34 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t34-collection-values") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T100 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t100-ctor-unit") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T396 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t396-ctor-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T399 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t399-inj-coherence-convention") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T401 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t401-inj-ctor-distinct") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T405 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t405-hook-attribute") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T406 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t406-ctor-algebraic-attribute") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T407 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t407-overload-uncovered") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T413 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t413-inj-no-subsort-pair") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T421 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t421-next-control") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T465 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t465-total-with-function") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T493 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t493-injective-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T810 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t810-mint-carrier") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_T836 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t836-written-facts-no-denotation") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BRIEF : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "#brief") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def GK_NODE_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (1024 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_DEPTH_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (64 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_AXIOM_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (64 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_DECL_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (64 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_TERM_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (48 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_POOL_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (10 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_LAW_CAP : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (128 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_ROUNDS : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (6 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def GK_TERM_SIZE : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (16 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FC_INSTANCES : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (216 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FC_TERMS : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (14 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def FC_SENTENCES : UInt64 :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (160 : UInt64)) : KayoRes UInt64) with
  | .ok v => v
  | .refused _ => default

def FC_STEPS : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (160 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def COUNT_STATES : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (400 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def T397 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t397-functional-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T400 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t400-ctor-functional") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T332 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t332-ovl-fun-lhs-int") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T818 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t818-kore-anywhere-apart") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T493 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t493-injective-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def ONE_WAY_FUNCTION : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "injective-function-symbol-meaning") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def APARTNESS : (List String) :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure ["constructor-attribute-meaning", "constructor-cycle-through-injection", "constructor-terms-finite", "functional-attribute-meaning", "injective-attribute-meaning", "injective-function-symbol-meaning"]) : KayoRes (List String)) with
  | .ok v => v
  | .refused _ => default

def IO_RESULTS : (List String) :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure ["SortIOInt", "SortIOString", "SortIOFile"]) : KayoRes (List String)) with
  | .ok v => v
  | .refused _ => default

def START_SPLITS : Int :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure (6 : Int)) : KayoRes Int) with
  | .ok v => v
  | .refused _ => default

def T423_SPLIT : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t423-unstated-fact-conditional-end (7)") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T836 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t836-written-facts-no-denotation") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T842 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t842-carrier-bound-nomodel") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T176 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t176-count-empty-needle") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T207_m6points : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t207-hook-result-sort") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T214 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t214-eq-nonexec-owise") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T260 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t260-cell-collection-subsort") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T440 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t440-hookless-token-dv") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T104 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t104-kseq-attributes") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T710 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t710-ctor-terms-finite") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T464 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t464-total-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T469 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t469-rangemap-element-choice-writings") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T495_m6points : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t495-bytes-foreign-enum-value") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T712 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t712-chrchar-surrogate") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T766 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t766-token-sort-only-tokens") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T770_m6points : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t770-io-result-error-sorts") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T787 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t787-io-world-results") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T790 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t790-hook-constant-recognition") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T801_m6points : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t801-injective-function-symbol") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T802 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t802-string-surrogate-characters") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T197 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t197-overload-ctor") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T407_m6points : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t407-overload-uncovered") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def COUNT_CTOR : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t400-ctor-functional") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def COUNT_INJECTIVE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t493-injective-attribute-alone") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def BLOCKS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "rule-blocks-with-undefined-result") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def DOMAIN : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "dv-outside-domain") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def NUMERAL : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "priority-not-a-numeral") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T770_m5probe : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t770-io-result-error-sorts") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T801_m5probe : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t801-injective-function-symbol") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def ZERO : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "float-zero-literal-sign") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T290 : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t290-float-literal-neg-zero") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def FLOAT_MATCH : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "float-match") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def DECLARED : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "hook-at-declared-sort") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T207_m5probe : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t207-hook-result-sort") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T407_m5probe : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t407-overload-uncovered") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def T495_m5probe : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "kk:t495-bytes-foreign-enum-value") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def NAMELESS : (List String) :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure ["STRING.floatFormat", "FLOAT.max", "FLOAT.min", "FLOAT.maxValue"]) : KayoRes (List String)) with
  | .ok v => v
  | .refused _ => default

def SWEPT : (List String) :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure ["undecided-match", "equated-constructor", "coll-match", "float-match", "total-bottom", "float-point-unread", "priority-off-form", "coll-key", "undecided-condition", "range-match", "equation-overlap", "eq-silent"]) : KayoRes (List String)) with
  | .ok v => v
  | .refused _ => default

def BASE : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "[] module M sort S{} [] symbol c{}() : S{} [] symbol f{}(S{}) : S{} [] symbol p{}(S{}, S{}) : S{} [] ") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def VALUES : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "symbol a{}() : S{} [constructor{}(), functional{}()] symbol b{}() : S{} [constructor{}(), functional{}()] symbol d{}() : S{} [constructor{}(), functional{}()] ") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def FUNCTION : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "symbol h{}(S{}) : S{} [function{}(), functional{}(), total{}()] ") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def HOOKED : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "hooked-sort I{} [hook{}(\"INT.Int\")] hooked-sort B{} [hook{}(\"BOOL.Bool\")] hooked-sort T{} [hook{}(\"STRING.String\")] ") : KayoRes String) with
  | .ok v => v
  | .refused _ => default

def LISTS : String :=
  let __kayo_hooks := __KayoHooks.empty
  match ((pure "hooked-sort N{} [hook{}(\"INT.Int\")] sort SortKItem{} [] hooked-sort L{} [element{}(el{}()), concat{}(cat{}()), unit{}(nil{}()), hook{}(\"LIST.List\")] hooked-symbol el{}(SortKItem{}) : L{} [function{}(), functional{}(), total{}(), hook{}(\"LIST.element\")] hooked-symbol cat{}(L{}, L{}) : L{} [function{}(), functional{}(), total{}(), hook{}(\"LIST.concat\")] hooked-symbol nil{}() : L{} [function{}(), functional{}(), total{}(), hook{}(\"LIST.unit\")] hooked-symbol size{}(L{}) : N{} [function{}(), functional{}(), total{}(), hook{}(\"LIST.size\")] symbol k{}() : SortKItem{} [constructor{}(), functional{}()] symbol g{}(SortKItem{}) : SortKItem{} [function{}()] ") : KayoRes String) with
  | .ok v => v
  | .refused _ => default


end KayoSpec
