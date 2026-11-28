import Lib.General.Geometry.ProperAtlas

/-! Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Homogeneous Noether normalisation and Galois closure of the cone over a variety.
Homogeneous coordinates of points under a projective embedding; global functions constant on
components. -/

open Fin MvPolynomial Finset Function Finite IsScalarTower FaithfulSMul Algebra Ideal RingHom

namespace CutsOutLocus

variable {k L ι A B C : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A] {u : A}
  [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] {g : ι → B} {v : ι → A} {d} (Λ : Fin (d
  + 1) → homogeneousSubmodule ι k 1) {F : MvPolynomial ι k} (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L)

variable (k g v) in def IsHomogSolution := ∀ ⦃n F⦄, @IsHomogeneous _ k _ F n → F.aeval g = 0 →
  F.aeval v = 0

/-- For polynomials Λ_0,…,Λ_d over k and a family v of elements of a k-algebra, the tuple of
values Λ_j(v). -/
noncomputable abbrev evalForms v j := ((Λ j).1.aeval v : A)

@[grind =>] lemma aeval_smul_of_isHomogeneous {n} : F.IsHomogeneous n → aeval (u • v) F =
  u ^ n * aeval v F := (eval₂_mul_of_isHomogeneous · ..)

lemma IsHomogSolution.of_ker {D} [CommRing D] [Algebra k D] (ψ : A →ₐ[k] D) : (∀ r, φ r = 0 →
  ψ r = 0) → IsHomogSolution k g (φ ∘ v) →
  IsHomogSolution k g (ψ ∘ v) := by simp [IsHomogSolution, comp_def, ← comp_aeval_apply]; tauto

lemma IsHomogSolution.map : IsHomogSolution k g v → IsHomogSolution k g (φ ∘ v) :=
  of_ker 1 φ (by simp)

lemma IsHomogSolution.smul (u : C) : IsHomogSolution k g v → IsHomogSolution k g (u • φ ∘ v) :=
  (by grind [IsHomogSolution]) ∘ map φ

@[simp] lemma evalForms_map v : evalForms Λ (φ ∘ v) =
  φ ∘ evalForms Λ v := by simp [comp_aeval_apply, comp_def]

@[simp] lemma evalForms_smul : evalForms Λ (u • v) = u • evalForms Λ v := by simp [funext_iff,
  aeval_smul_of_isHomogeneous (Λ _).2]

lemma IsHomogSolution.refl : IsHomogSolution k v v := by tauto

attribute [local instance 10] FractionRing.liftAlgebra ker_isPrime

variable {Λ} {g : ι → L} [CharZero k] [Finite ι]


end CutsOutLocus

open CategoryTheory AlgebraicGeometry CutsOutLocus CommAlgCat ProjSpace Over Category
variable {k ι F} [Field k] {R} [Algebra R.1 k] {Y : Over (Spec R)} [Finite ι] (L : LineBundle _ ι)
  {A B : CommAlg k} (x x' : PointsIn Y A) (v : ι → A) [Field F] [Algebra k F] [hL :
  Fact (L.IsProjEmbedding Y.hom)]

/-- The vector v in A^ι is a vector of homogeneous coordinates, for L, of the A-point x of Y,
and some coordinate v_i is a unit. -/
abbrev IsUnimodCoords := L.IsHomogCoords x.1.left v ∧ ∃ i, IsUnit (v i)

variable {L x x' v} {ξ : PointsIn Y (of k F)} {g i} (hξ : IsUnimodCoords L ξ g)

section

omit [Finite ι]

lemma IsUnimodCoords.map_unit_smul (h : IsUnimodCoords L x v) (φ : A ⟶ B) (u : Bˣ) :
  IsUnimodCoords L (x.map φ) (u • φ ∘ v) :=
  ⟨(h.1.map hL.1.1 h.2.choose_spec _).smul u.isUnit, h.2.imp (by simp_all [IsUnit.map])⟩

lemma IsUnimodCoords.comp (h : IsUnimodCoords L x v) (φ : A ⟶ B) :
  IsUnimodCoords L (x.map φ) (φ ∘ v) := by simpa using h.map_unit_smul φ 1

lemma IsUnimodCoords.ext (h : IsUnimodCoords L x v) (H : IsUnimodCoords L x' v) : x =
  x' := congr(⟨$(OverMorphism.ext
  (hL.1.eq_of_isHomogCoords (by erw [w, w]) h.1 H.1 (by grind [LineBundle.IsHomogCoords])))⟩)

end

include hξ
