import Lib.PadicComparison.HodgeTate.HodgeTatePairs
import Lib.PadicComparison.Descent.VDescent
import Lib.PadicComparison.Crystalline.TestGenericFibre
import Lib.Cohomology.ProjectiveLine.PerfectLine
import Lib.PadicComparison.Duality.IntegrationOverLine
import Lib.Cohomology.Kunneth.LerayHirschBasis
import Lib.Cohomology.PointClass.LocusEquations
import Lib.Cohomology.PointClass.HomogeneousCoords

/-! Known result: The Kummer sequence, the Chern class of O(1) and the projective line formula
(tilted O/p coefficients). Here the formula H(P¹×S) = H(S) ⊕ H(S)·η is given in Leray–Hirsch form
for a coefficient theory on test rings. For tilted O/p coefficients it comes from the perfected
projective line, glued from two perfect discs. Source: SGA 4½; SGA 5 VII (Jouanolou); Milne, Étale
Cohomology VI.10; Scholze, p-adic Hodge theory for rigid-analytic varieties.

Comparison of cohomology theories by duality, using a diagonal kernel on products of P¹. For torsion
coefficient theories in which the projective line is computed, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Source: for the known theorems, SGA 4, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison; the route is in the spirit of Dold–Puppe dualisability.

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Projective line formula for tilted O/p coefficients via a left inverse of cup with η.
Projective line formula for mod-l cohomology over bases mapping to fields or C_p. Loci keeping
coincidences among finitely many maps to a proper functor form a cover. Comparison property for
opens of affine space in (P¹)^d and standard étale charts. Pull-back along a finite linear
projection to projective space is injective (transfer). -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section

section

open AddMonoidAlgebra CategoryTheory projLine TotalH TensorProduct Limits ShortComplex

set_option backward.isDefEq.respectTransparency false

attribute [-simp] Bool.cond_eq_ite

attribute [local simp] Bool.cond_true Bool.cond_false

variable {C} [Category C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}

variable {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ :
  Theory g) {S : AbFunctor C} [HasFlatValues S]

end

section

open CategoryTheory CommAlgCat Finsupp Ideal TotalH MonoidalCategory

section

seal locConstCoeff projLine

set_option backward.isDefEq.respectTransparency false

variable {C} [Category C] {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A}
  {M : TorsionCoeff g}

variable (A) (k : Type) [Field k] [Algebra A k]

variable [PreValuationRing A]

end

open CartesianMonoidalCategory Finset IsLocalRing projLine Subfunctor relFreeAb

open Polynomial hiding comp

set_option backward.isDefEq.respectTransparency false

variable {Γ} [Category Γ] {ℓ d} {A B R T : Type} [CommRing A] {g : Γ ⥤ TestOver A} [CommRing B]
  [CommRing R] {E Y : TestOver A ⥤ Type 1} {U V : Subfunctor Y} [CommRing T] [Algebra A T]
  (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

variable (A T) in
/-- For an A-algebra T, its functor of points c ↦ Hom_A(T, c) on tests over A. -/
abbrev testSpec := (ObjectProperty.ι _ : TestOver A ⥤ _) ⋙ reprBy (of A T)

/-- A point ψ of Spec T with values in a test A-algebra c, viewed as an A-algebra homomorphism T
→ c. -/
abbrev testSpec.asAlgHom {c} (ψ : testSpec A T c) : T →ₐ[A] c.1 := ψ.1.hom

/-- For e: A[X_1,…,X_d] ≅ T, the map from Spec T to (P¹)^d on tests over A sending ψ to the
points (ψ(e X_i) : 1). -/
def affineToLines : testSpec A T ⟶ ringOf (𝟭 _) ⋙ projLinePow (Fin d) :=
  ⟨fun _ ↦ ↾fun ψ i ↦ affinePt (testSpec.asAlgHom ψ (e (.X i))), fun _ _ _ ↦
  congr(↾fun _ _ ↦ $(.symm (map_affinePt ..)))⟩

seal Finset.sum in
instance : Mono (affineToLines e) := mono_of_app_injective fun c ψ χ
  h ↦ congr(⟨$((cancel_epi (isoMk e).1).1 (by ext; exact affinePt_injective congr($h _)))⟩)

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

namespace ComparedTheory

variable (L : D.IsGood (relFreeAb IdealFamily.ofMaximalIdeal.topLocus)) [Algebra A R] (P :
  StandardEtalePair R)

open AdjoinRoot Ideal.Quotient testSpec Finsupp

include L

end ComparedTheory

end

open MvPolynomial CategoryTheory Ideal Function MonoidalCategory CartesianMonoidalCategory

