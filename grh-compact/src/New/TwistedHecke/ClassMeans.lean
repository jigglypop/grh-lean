import New.TwistedHecke.TwistingData

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: An approximate projector from averages over generic matrices (see
New.TwistedHecke.ElementaryDivisors).

This file: Integral conjugation-invariant means on generic Levi matrices splitting evaluation at 1
by weight. -/

open IsLocalRing Module Nat Finset Finsupp LinearMap Matrix MvPolynomial Submodule

attribute [-simp] coe_units_inv mulVec_single

attribute [local simp] Finset.mul_sum Fintype.sum_prod_type LinearMap.ext_iff restrict_apply mulVec
  Matrix.mul_apply Matrix.trace coeff_sum eval_monomial map_eval RingHom.map_det _root_.funext_iff

variable {k D : ℕ} {W O σ : Type} [CommRing W] [IsLocalRing W] [CommRing O] (τ : Fin k → ℕ)
  (ι : W →+* O) [Fintype σ]

lemma ClassMean.map_C_mul_mul_C {ν} (A B : Matrix σ σ O) (X : Matrix σ σ (MvPolynomial ν O))
    (l : Dual O _) : (A.map C * X * B.map C).map l = A * X.map l * B := ext
    (by simp [mul_comm (∑ _, _), C_mul', mul_left_comm])

attribute [local simp ←] ClassMean.map_C_mul_mul_C Matrix.map_map Matrix.map_mul monomial_sum_prod
  cast_prod cast_sum kroneckerPi_map kroneckerPi_mul mul_assoc

variable (σ) [IsDomain O] [CharZero O] [ValuationRing O]
