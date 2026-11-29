import Lib.Shimura.ThetaGroup.ComplexComparison

/-! Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre.
The form here holds over any valuation ring of the complex numbers (not noetherian, any rank), but
only for maps of complex tori that multiply a theta polarisation, whose kernel is killed by a unit
of the ring, by an integer. The map and the identity of bundle classes extend together, and points
extend by properness. Source: S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990), 1.2/8 and
4.4/1; G. Faltings, C.-L. Chai, Degeneration of Abelian Varieties (1990), I.2.7; L. Moret-Bailly,
Pinceaux de variétés abéliennes, Astérisque 129 (1985), II.3.5.

This file: Polarisation-multiplying isogenies of complex tori extend to abelian schemes over
valuation rings. -/


open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Over Category LineBundle PointFn
variable {V ι κ O} [FinComplexSpace V] [CommRing O] [ValuativeArc O] {A A' :
  Over (Spec ⟨O⟩)} [AddObj A'] {s' : V →+ (_ ⟶ A')} [Finite κ] [IsAbelianScheme A] [Finite ι] (u :
  Uniformisation A V) {N : LineBundle _ ι} {B χ θ} (h : HasThetaCoords u.L (atGeneric
  u.expMap) N B χ θ) [IsPosRiemann B] (k₀ : ∀ l ∈ u.L, s' l = 0) {n : ℕ} (hn : IsUnit (n : O)) (H :
  ∀ a ∈ B.dualLattice, n • a ∈ u.L ∧ ∃ Φ, IsTranslationLift N (u.expMap a) Φ) [IsProper A'.hom] {M :
  LineBundle _ κ} (hM : M.IsProjEmbedding A'.hom)
include h k₀ hn H hM

attribute [-simp] lift_left

