import Lake
open Lake DSL

package «banach-pep» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «BanachPEP» where
  roots := #[`BanachPEP]
