import Lib.General.Algebra.JetChainRule

/-! General lemmas of commutative and general algebra (textbook or folklore).

A step of the proof of: Sharpness of Katz's divisibility for invariant derivatives on a CM formal
group.

This file: Coefficients of substituted p-adic series; bounds by products over columns; lowest
terms. -/

open Finset _root_.Nat Fin Finsupp IsUltrametricDist MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {I X R : Type} [CommRing R] {H H' : MvPowerSeries X
  ℂ_[p]} {D D' : X →₀ ℕ} {N k k' r r'} {a : ℂ_[p]} (c : X → _) (g : PowerSeries ℂ_[p]) (w : X → ℕ)

variable [Fintype X]

open MvPolynomial

/-- For g ∈ ℂ_p[[t]] and a linear form ∑ c_x z_x in finitely many variables, the coefficient of
z^D in g(∑ c_x z_x) is (∏ c_x^{D_x}) · |D|! · g_{|D|} / ∏ D_x!, with |D| the total degree
and g_n the n-th coefficient of g. -/
@[simp] lemma coeff_subst_linearSeries : (g.subst (linearSeries c)).coeff D = (∏ x, c x ^ D x) *
    (D.degree ! * g.coeff D.degree) / ∏ x, ↑(D x)! := by
  simpa [aeval_monomial, prod_fintype, smul_pow, prod_smul, -aeval_eq_bind₁, X_pow_eq_monomial,
    linSubst, ← monomial_sum_one, ← single_finsetSum, field, Finset.prod_eq_zero_iff,
    degree_eq_sum, mul_comm] using! jet_subst_linearSeries _ (monomial D 1) g

@[simp] lemma rescale_subst_linearSeries : rescale (fun _ ↦ a) (g.subst (linearSeries c)) =
  (g.rescale a).subst (linearSeries c) := ext (by simp [prod_pow_eq_pow_sum, degree_eq_sum, field])
