import Lib.General.Geometry.ReducedClosure
import Lib.Shimura.GoodReduction.ThetaOrthogonality

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Normal generation of sections on abelian varieties, kept under good reduction (known
result; see Lib.Shimura.ThetaNormality.RiemannRelation).

This file: Every point is centre of a rank-one valuation at a dense complex point. Finite products
of proper schemes over a base are proper. Sup-norm balls of theta functions: powers of balls are
balls, rank of reduction. -/

open Ideal IsLocalRing AlgebraicGeometry CategoryTheory CommRingCat IsIntegrallyClosed Module
  MvPolynomial NNReal Set Valuation ValuativeRel Scheme AlgebraicGeometry.Spec
  IsLocalization.AtPrime

/-- A finite product of proper schemes over S is proper over S. -/
instance isProper_pi {S J} [Finite J] {A : J → Over S} [h : ∀ l, IsProper (A l).hom] :
    IsProper (∏ᶜ A).hom := let P : MorphismProperty _ := @IsProper
  have := MorphismProperty.HasOfPostcompProperty.of_le P _ @IsProper.toIsSeparated
  (P.over_iso_iff (Limits.PreservesProduct.iso (MorphismProperty.Over.forget P ⊤ S) (⟨_, h ·⟩))).1
    (MorphismProperty.Comma.prop _)

attribute [-simp] Subtype.forall

variable {ι V : Type} [FinComplexSpace V] {L : Submodule ℤ V} {B : LatticeForm L} {χ g u} {f :
  V → ℂ} {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring
  (V → ℂ)} (R) {A} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m) (G : HasGoodReduction B χ
  v r) (hf : f ∈ B.thetaSpace χ) (f0 : f ≠ 0) {L₀ ζ} (le : L ≤ L₀) [IsFullRankLattice L₀] (Z :
  IsAppellHumbert (L := L₀) B ζ) (Hf : f ∈ B.thetaSpace (L := L₀) ζ) (Hg : g ∈ B.thetaSpace (L :=
  L₀) ζ) (s : ∀ u ∈ B.dualLattice (L := L₀), B.thetaShift u f ∈ M) (dv : ∀ u, r • u ∈ L → u ∈ L₀)

/-- The m-th power of the R-span of the x_i in A, that is, the values at x of the forms of
degree m over R. -/
abbrev formSpan := Submodule.span R (range x) ^ m

lemma map_homogeneousSubmodule_eq_formSpan : (homogeneousSubmodule ι R m).map (aeval x).toLinearMap
  = _root_.formSpan R x m := by simp [Submodule.map_pow, ← homogeneousSubmodule_one_pow R m,
  Submodule.map_span, homogeneousSubmodule_one_eq_span_X, ← range_comp']

@[simp] lemma thetaNorm_zero : B.thetaNorm v 0 = 0 := by simp [range, LatticeForm.sizeAt]

lemma thetaNorm_pow : (a • B).thetaNorm v (f ^ a) =
  B.thetaNorm v f ^ a := by simp [iSup, range, sizeAt_pow, ↓iSup_pow]

variable [IsFullRankLattice L]

lemma IsAmpleType.thetaNorm_thetaShift (G : IsAmpleType B χ) (hu : u ∈ B.dualLattice) :
  B.thetaNorm v (B.thetaShift u f) = B.thetaNorm v f := have := G.2
  .trans (iSup_congr (G.sizeAt_thetaShift ⟨_,
    G.exists_nsmul_mem_of_mem_dualLattice.imp (by tauto)⟩)) (Equiv.addRight _).iSup_comp

/-- The ball of radius ‖f‖: the module, over the valuation ring of v, of theta functions in
`RealComplexForm.thetaSpace` whose size `LatticeForm.sizeAt` is at most ‖f‖ at every torsion
point. -/
noncomputable def HasGoodReduction.normBall (_ : HasGoodReduction B χ v r) f :=
  (B.thetaSpace χ).restrictScalars v.valuationSubring ⊓ ⨅ x : torsionPoints L,
  Submodule.comap ((.proj 0 ∘ₗ B.thetaShift x).restrictScalars _) (v.leSubmodule (B.thetaNorm v f))

@[local simp, local grind =] lemma HasGoodReduction.mem_normBall : f ∈ G.normBall g ↔
  f ∈ B.thetaSpace χ ∧ B.thetaNorm v f ≤ B.thetaNorm v
  g := by simpa +contextual [normBall, ciSup_le_iff (bddAbove_of_mem_sizes ⟨G.1, _⟩)] using by tauto

@[local grind .] lemma HasGoodReduction.thetaShift_mem_normBall : u ∈ B.dualLattice → f ∈ G.normBall
  g → B.thetaShift u f ∈ G.normBall g := by grind [G.thetaNorm_thetaShift, G.thetaShift_mem_of_dual]

include G in
omit [IsFullRankLattice L] in
lemma HasGoodReduction.pow j : HasGoodReduction (r ^ j • B) (χ ^ r ^ j) v r := { G.nsmul (by grind
  [HasGoodReduction]), G with dual_torsion := G.dual_torsion.imp' (· * r ^ j) (by simp_all [G.3,
  mul_smul, mem_dualLattice_nsmul]) }

open Submodule

variable {W : Type} [AddCommGroup W] [Module v.valuationSubring W] {x : W →ₗ[_] _}
  (h : x.range = G.normBall f)

include hf f0 h
