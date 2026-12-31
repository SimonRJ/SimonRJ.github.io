import Lake
open Lake DSL

package "RootPolytopeProjections" where
  version := v!"0.1.0"
  packagesDir := "C:/fr-kernel-packages"
  buildDir := "C:/root-polytope-projections-kernel-build"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩,
    ⟨`warningAsError, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "6f6d267d6dab648062ec50502204cf512cd7274f"

@[default_target]
lean_lib RootPolytopeProjections

