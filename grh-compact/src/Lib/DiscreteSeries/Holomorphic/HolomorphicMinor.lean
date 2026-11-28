import Lib.DiscreteSeries.CuspKernel.SchurOrthogonality

/-! Part of: Holomorphic discrete series: highest coefficient and reproducing property (known
result; see Lib.DiscreteSeries.Holomorphic.HolomorphicExtension).

This file: Highest coefficient is holomorphic; circle mean and reproducing property of holomorphic
functions. -/


open Finset Int MeasureTheory ComplexConjugate Complex Circle
variable {n} [Fintype n] {ε o Φ F} [Fintype Φ] {u : Φ → _} (ho : @IsPosFirstOrder n ε o)
  (hu : ∀ τ, IsKDominant ε o (u τ)) (hF : IsHolOfWeight ε o u F)
attribute [local simp] holMinorsPi holMinors sum_nonneg zpow_add₀ weightMinors_ite_eq_zpow
  ite_eq_iff prod_ne_zero_iff fieldEq diagTorus Measure.real

@[simp] lemma holMinorsPi_one : holMinorsPi ε u 1 = 1 := by simp

include ho hu

include hF

-- The mean over the rotations of the base point.