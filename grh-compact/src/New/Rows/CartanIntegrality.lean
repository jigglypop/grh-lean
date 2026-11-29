import New.Rows.MonomialCoefficientVector
import Lib.SiegelWeil.SingularForms.SingularForms
import Lib.Weil.DualPair.FourierCoefficient

/-! Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Denominator lost by the Cartan product at the glued lattice. -/
seal Finset.univ Finset.sum Finset.prod

namespace DividedSplitting

open Matrix ComplexConjugate Finset Fintype IsUltrametricDist Ideal Modulus
attribute [local simp ←] map_inv coe_units_inv
variable {E r n N m a l} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m]
  [Fintype a] [Fintype l] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) {p}
  [Fact p.Prime] [ι : PadicPlace p] {M : ℕ} [NeZero M] (hM : ↑M ∈ (O.levelModulus 1 false).ideal)

/-- The exponent ∑_τ (|a|·∑_{h<|N|} k⁺(τ, h) + |m|·∑_{h<|m|} k⁻(τ, h)), for the index sets a, N,
m of the splitting and the weights k⁺, k⁻ of O. -/
noncomputable def loss := ∑ τ, (#(univ.map V.dividedEmb) * (range (card N)).sum (O.colsPlus τ) +
  card m * (range (card m)).sum (O.colsMinus τ ·))

include hM

