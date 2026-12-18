import Lake
open Lake DSL

package «kayo-prelude» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib KayoPrelude where
  roots := #[`KayoPrelude, `KayoPrelude.Tests]
