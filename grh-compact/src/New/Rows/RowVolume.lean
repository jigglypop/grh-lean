import New.Trace.GoodFormTransfer

/-! Part of: The rows repay the cost of the idle directions (see New.Rows.LiftVolumeHeight).

This file: Volume of the chain on rows factors into volumes of single lifts. -/

open Finset Fint LinearMap Module

variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

/-- The lift Θ_ϑ: the composite `Data.iotaAtLevel` of the m theta lifts for the twist ϑ, restricted
to the rows. -/
noncomputable abbrev Data.Θ (ϑ : D.MFoldTwist) := D.iotaAtLevel ϑ ∘ₗ D.rows.subtype

