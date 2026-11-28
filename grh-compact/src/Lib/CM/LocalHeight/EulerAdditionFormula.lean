import Lib.CM.KroneckerLimit.LogTheta

/-! Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion
translates (known result; see Lib.CM.LocalHeight.IntegralParameter).

This file: Integral series in the formal parameter along linear forms; Euler's addition formula. -/

open MvPowerSeries Finset Fin

namespace CMLattice

variable {d} [PrimeSevenModEight d] {C : CMLattice d} {p} [Fact p.Prime] [PadicPlace p] {I X : Type}
  [Fintype I] [Fintype X] (μ : I → X → ℂ_[p])

attribute [scoped simp low] sum_univ_four PowerSeries.coe_substAlgHom
