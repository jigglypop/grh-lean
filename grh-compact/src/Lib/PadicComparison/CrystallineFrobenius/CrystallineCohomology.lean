import Lib.ClassField.Places.DecompositionLocal
import Lib.Cohomology.ProjectiveLine.NormalizationPullback
import Lib.General.Geometry.ChartedSchemes
import Lib.PadicComparison.Primitive.PrimitivePeriods
import Lib.PadicComparison.HodgeTate.HodgeTatePairs
import Lib.Shimura.AbelianScheme.Specialisation
import Lib.Cohomology.Etale.EllAdicCohomology
import Lib.PadicHodge.Crystalline.RegularityFrobenius
import Lib.PadicComparison.Crystalline.CrystallineClasses

/-! Known result: The congruence relation for the crystalline Frobenius. In the literature,
characteristic polynomials are compared through cycle classes. Here a relation among Frobenius
twists of maps, given on points of the special fibre, is carried directly to a relation among
operators on crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math.
100, §4.2.3, through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over
finite fields, 1974, Invent. Math. 23, Thm 2(2); for a ramified base, Berthelot–Ogus, F-isocrystals
and de Rham cohomology I, 1983, Invent. Math. 72.

Known result: For smooth proper reduction, ℓ-adic cohomology is unramified and Frobenius relations
pass to it. Here, over the valuation ring of a place, a relation among Frobenius-twisted maps that
holds at every geometric point of the special fibre holds on ℓ-adic cohomology. In particular,
inertia acts trivially. Source: Stacks project, Tags 0GKD (SGA4 XVI 2.2) and 03SN (SGA5 XV);
Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki 355 (1969).

Known result: The primitive comparison theorem and the period isomorphism. The version here is for
constant coefficients and smooth proper algebraic varieties, with cohomology on test rings and the
maximal ideal put into the coefficients. It is deduced from the duality comparison on products of
projective lines, without almost finiteness. Source: P. Scholze, p-adic Hodge theory for
rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method, B. Zavyalov,
Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and Appl. 1.3.4;
Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: Finiteness and Galois continuity of p-adic étale cohomology. The version here is for
smooth proper varieties over an algebraic closure of Q and constant coefficients, with integral
coefficients defined as Witt vectors of the mod p functions. Finiteness is lifted from finiteness
modulo p, which comes with the primitive comparison. Source: SGA 4, Exp. XIV (Artin), finiteness for
proper morphisms; Scholze 2013 Thm 1.1; by duality, Zavyalov arXiv 2301.03821 Appl. 1.3.4.

This file: p-adic etale cohomology of smooth proper varieties is finite with continuous Galois
action. Natural Galois-equivariant period map, bijective for smooth proper varieties. Frobenius
relations on special-fibre points pass to l-adic cohomology; inertia acts trivially. p-adic
cohomology is crystalline and its Frobenius satisfies the congruence relation. -/

section

open CategoryTheory ModuleCat.Algebra
variable {p} [ThePrime p] {R : CommRingCat} [Algebra R Ω] {Y} [@IsCharted R Y Ω _ _]
  [AlgebraicGeometry.IsProper Y.hom]

/-- Let Ω, the algebraic closure of ℚ, be an R-algebra, and Y proper over R and charted over Ω
(`IsCharted`). Then Hⁿ(Y_Ω, ℤ_p), computed on test rings, is a finitely generated
ℤ_p-module for every n.

Known result: Finiteness and Galois continuity of p-adic étale cohomology. -/
axiom finite_padic_cohomology
    {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra (↑R : Type) Ω] {Y : CategoryTheory.Over (AlgebraicGeometry.Spec R)} [IsCharted Y Ω] [AlgebraicGeometry.IsProper Y.hom] (n : ℕ) : Module.Finite ℤ_[p] (H (freeAb (testIncl ⋙ geomPoints R Ω Y))
  ellAdicCoeff n)

instance {n} : Module.Finite ℚ_[p] (ellAdicCohom R Ω n ⟨Y⟩) :=
  (finite_padic_cohomology n).base_change ..

open TensorProduct Function AlgebraicGeometry Functor AlgebraTensorModule Comparison PadicTest
  Module
variable {p : _} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω] {e : Ω →+* PadicAlgCl
  p} (he : ∀ r, e (algebraMap R Ω r) = (algebraMap R OC r).1) {S} [CommRing S] [Algebra Ainf S]
  [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] (K) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] S K] {Ψ} (θ :
  asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n) {Γ} [Group Γ] [MulSemiringAction Γ Ω]
  [SMulCommClass Γ R Ω] {j : Γ → Gp p} (hj : ∀ g x, j g (e x) = e (g • x))

instance (M : ModuleCat ℚ_[p]) : CompatibleSMul ℤ_[p] ℚ_[p] K M :=
  IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors _) ..

end

namespace ellAdicCohom

open CategoryTheory AlgebraicGeometry CommRingCat ellAdicPull Comparison
variable {ℓ} [ThePrime ℓ] {R : CommRingCat} [Algebra R Ω] {Γ} [Group Γ] [MulSemiringAction Γ
  Ω] [SMulCommClass Γ R Ω] {A : ClosurePlace} (hR : ∀ r, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom] {n p f : ℕ} [Fact p.Prime] (hp :
  A.valuation p < 1) {U : PointFunctor} (hX : ∀ B, U B → (p : B) = 0) (j)

include hR hℓ hp

end ellAdicCohom

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

