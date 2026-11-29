import Lib.General.LinearAlgebra.CommonEigenvectors

/-! Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Flatness over a local ring from constant Hilbert ranks, by standard monomials and
determinants. -/

noncomputable section


open AddSemigroupIdeal Finsupp Set
variable {ι κ J A k K : Type} [CommRing A] [Field k] (φ : A →+* k) {d : ℕ}
  (T : Ideal (MvPolynomial J A)) [Finite J] [IsLocalHom φ]

instance : Fintype (@degree J ℕ _ ⁻¹' {d}) := (finite_of_degree_eq d).fintype

/-- Every monomial ideal in variables J that omits at most σ i monomials of degree r^i for all i
≤ d does so for all i. -/
def IsCutDegree (J : Type) d r (σ : ℕ → ℕ) := ∀ M : AddSemigroupIdeal (J →₀ ℕ),
  (∀ i ≤ d, (degree ⁻¹' {r ^ i} \ M.1).ncard ≤ σ i) → ∀ i, (degree ⁻¹' {r ^ i} \ M.1).ncard ≤ σ i

/-- For a subgroup T of an additive group G, the integer part of the square root of the number
of y in G with r^j y in T. -/
def thetaRanks {G} [AddGroup G] (T : AddSubgroup G) (r j : ℕ) :=
  (Nat.card {y // r ^ j • y ∈ T}).sqrt

open MvPolynomial Module Submodule Ideal.Quotient Classical Matrix LinearMap Finite

/-- The image of the submodule W of the polynomial ring A[X_J] in the quotient by the ideal T. -/
abbrev imageMod := Submodule.map (mkₐ A T).toLinearMap

/-- The ideal I contains X_c − 1; modulo I, forms of degree r^j span dimension σ j; for j ≤ i,
those in I are exactly those vanishing at all points p a. -/
structure IsCutOut r i (σ : ℕ → ℕ) c (p : ι → _) (I : Ideal (MvPolynomial J k)) where
  X_sub_one_mem : X c - 1 ∈ I
  rank j : finrank k (imageMod I (homogeneousSubmodule J k (r ^ j))) = σ j
  mem_iff_vanish : ∀ j ≤ i, ∀ f ∈ homogeneousSubmodule J k (r ^ j), f ∈ I ↔ ∀ a, eval (p a) f = 0

attribute [local simp] map_eval coeff_map eq_zero_iff_mem coeff_sum Matrix.map RingHom.map_det
  Finset.prod_eq_zero_iff

instance : Module.Finite A (homogeneousSubmodule J A d) := of_fg (homogeneousSubmodule_fg ..)

