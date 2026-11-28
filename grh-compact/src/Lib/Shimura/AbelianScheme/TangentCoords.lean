import Lib.Shimura.IntegralModel.GroupBaseChange

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Lie algebra via étale charts and square-zero extensions; action matrices; signature
condition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat Spec Over Matrix IsLocalRing


variable {S X : Scheme} {A : Over S} {ι O R M : Type} {B C C' D : CommRingCat} {V} (f : X ⟶ S)
  [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} (ψ : C ⟶ C') (z : ι → Γ(A.1, V)) (y : .mk t ⟶ A)
  [CommRing O] [ModuleObj O A] [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ
  M] [IsCentralScalar R M]

/-- The ring homomorphism ψ is surjective and its kernel has square zero. -/
class IsSqZeroExt where surjective_and_mul_eq_zero : (⇑ψ).Surjective ∧ ∀ a b, ψ a = 0 → ψ b = 0 →
  a * b = 0

/-- For ψ : C → C', the C-point y of the group scheme A becomes 0 in A(C'). -/
def IsInfinitesimal := (homMk _ : mk (map ψ ≫ t) ⟶ _) ≫ y = 0

/-- For a C-point y of A, the vector of differences z_i(y) − z_i(0) in C of the values of the
functions z_i at y and at the zero point. -/
def tangentCoords i := PointFn.ofSection (z i) C y.1 - PointFn.ofSection (z i) C (0 : mk t ⟶ A).1

/-- The z_i are regular on V and étale coordinates for f: along square-zero extensions C → C',
points in V lift uniquely over S with any prescribed lifts of the values z_i. -/
def IsEtaleChart V (z : ι → Γ(X, V)) := ∀ ⦃C D ψ⦄ [@IsSqZeroExt C D ψ] ⦃t⦄ x l, LandsIn x V →
  x ≫ f = map ψ ≫ t → ψ ∘ l = (PointFn.ofSection · _ x) ∘ z → ∃! y : mk t ⟶ mk f, map ψ ≫ y.1 = x ∧
  (PointFn.ofSection · C y.1) ∘ z = l

variable (R M) in
abbrev sqZeroReduction := specMap (fstHom R R M).1

instance isSqZeroExt_fstHom : IsSqZeroExt (ofHom (fstHom R R M).1) := ⟨fst_surjective, by aesop⟩

variable (A) in
/-- The functions z are coordinates at 0 over s where O acts by matrices m. -/
def IsLieChart [Fintype ι]
    s V z (m : O → Matrix ι ι B) := IsEtaleChart A.hom V z ∧ ∀ ⦃C φ t⦄, map φ ≫ s = t →
  LandsIn (0 : mk t ⟶ A).left V ∧ ∀ ⦃D ψ⦄ [@IsSqZeroExt C D ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
  (∀ a, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y) ∧ ∀ x, IsInfinitesimal ψ x →
  tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x

/-- Some vector X with a unit coordinate has m(a)X = ρ(a)X for all a in O, and m(b) − ρ(b')·1 =
Xξᵀ for some vector ξ. -/
def HasSignature [Fintype ι] (ρ : O →+* R) b b' (m : O → Matrix ι ι R) := ∃ X ξ k,
  IsUnit (X k) ∧ (∀ a, m a *ᵥ X = ρ a • X) ∧ m b - ρ b' • 1 = vecMulVec X ξ

variable {ψ z f y}
attribute [local simp] dotProduct funext_iff sq

lemma IsSqZeroExt.surjective (h : IsSqZeroExt ψ) : Surjective (map ψ) :=
  ⟨(PrimeSpectrum.isHomeomorph_comap _
  (⟨1, by simp [h.1.1 ·]⟩) fun _ _ ↦ ⟨2, by simp_all [h.1]⟩).3.2⟩

@[simp] lemma tangentCoords_zero : tangentCoords z (0 : mk t ⟶ A) = 0 := sub_self _

variable (hz : IsEtaleChart A.hom V z) (i : LandsIn (0 : mk t ⟶ A).left V) (hy :
  IsInfinitesimal ψ y) {χ}
include hy

lemma IsInfinitesimal.smul (c : O) : IsInfinitesimal ψ (c • y) := by simp_all [IsInfinitesimal]

variable {t' : Spec D ⟶ S} (a : mk t' ⟶ mk t) (e : a.left = Spec.map χ) [h : IsSqZeroExt ψ]

include e in
omit [IsSqZeroExt ψ] in
lemma IsInfinitesimal.precomp {φ : D ⟶ B} κ (w : χ ≫ φ = ψ ≫ κ) : IsInfinitesimal φ (a ≫ y) := by
  ext; simpa [*, Hom.zero_def, ← dsimp% a.w, ← map_comp_assoc, -map_comp] using congr(map κ ≫ $hy.1)

namespace IsEtaleChart

include hz i

end IsEtaleChart
