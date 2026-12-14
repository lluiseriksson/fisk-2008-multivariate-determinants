import Lake
open Lake DSL

package fisk_multivariate where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib FiskMultivariate where
  roots := #[`FiskMultivariate]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
