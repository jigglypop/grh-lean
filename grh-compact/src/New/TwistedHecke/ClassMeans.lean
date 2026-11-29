import New.TwistedHecke.DeepFormCost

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

/-- For ι: W → O and a in GL_k(W), the O-algebra endomorphism of polynomials in the entries of a
generic k×k matrix x given by substituting ι(a⁻¹) x ι(a) for x. -/
noncomputable def ClassMean.conjSubst (a : GL (Fin k) W) :=
  linSubst (a⁻¹.1ᵀ.kroneckerMap (ι · * ι ·) a.1)


variable (σ) [IsDomain O] [CharZero O] [ValuationRing O]

