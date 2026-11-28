import Lib.DiscreteSeries.Character.KTypeMultiplicity

/-! Part of: Discrete series character on the compact Cartan by orbital integrals; formal degree
(known result; see Lib.DiscreteSeries.Character.FormalDegree).

This file: Haar measure of U(p,q) as the measure of its open orbit on flags. Weyl's dimension
formula for U(n), as the mean square of the highest coefficient. Lower bound for products of
principal minors of conjugated positive diagonal matrices. -/
seal Finset.univ Finset.sum Finset.prod

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U
variable {n} [Fintype n] {o : n → ℤ} (ho : o.Injective) (ε : n → _) {b c}

include ho

omit ho

open Nat Orbital AddCircle HCParam

variable {n : _} [Fintype n] (h : ℕ) (u : GL n ℂ) (l f : n → ℤ)

/-- The matrix u*·diag(2^{f_i})·u, for u in GL_n(ℂ) and an integer vector f. -/
@[simp] noncomputable abbrev twoPowDiagConj := u.1ᴴ * diagonal ((2 : ℂ) ^ f ·) * u

attribute [local simp] zpow_nonneg prod_eq_zero_iff PosSemidef.conjTranspose_mul_mul_same
