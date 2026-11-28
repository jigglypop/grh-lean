import Lib.Shimura.AbelianScheme.Specialisation
import Lib.Shimura.ThetaGroup.SectionLifts

/-! Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
(known result; see Lib.Shimura.ThetaGroup.RigidFibres).

This file: Symmetric theta coordinates are unique; K(L) is killed by the order of the index set. -/

open AddChar AlgebraicGeometry CategoryTheory Fint Set Submodule Over

attribute [local simp] IsTranslationLift smul_smul

variable {R} [CommRing R] {A : Over (Spec ⟨R⟩)} {ι} {L :
  LineBundle A.1 ι} [AddObj A] {z Φ} {H : Type} [AddCommGroup H]

lemma IsTranslationLift.mul {w Ψ} (h : IsTranslationLift L z Φ) (h' : IsTranslationLift L w Ψ) :
  IsTranslationLift L (z + w) (Φ * Ψ) := by simpa [← comp_left, add_assoc] using! h.comp h'

lemma exists_isTranslationLift_iff [IsLocalRing R] :
    (∃ Φ, IsTranslationLift L z Φ) ↔ L.picClass.pairing
  (SemiCartesianMonoidalCategory.toUnit A ≫ z) (𝟙 A) = 0 := .trans ⟨(·.choose_spec.picClass_eq),
  exists_isSectionLift _⟩ (by simpa [Pic.pairing, add_comm] using! comm)

/-- A theta structure on N: coordinates X_t (t ∈ H, |H| invertible), each x ↦ ±x + η(s) lifting
to X_t ↦ c(s,t)X_{±(s+t)}, with c(s,−t) = c(t,s); X_s = X_0 on Lg, ∑_{l∈Lg} c(s,l)² = 0 off
Lg. -/
structure IsThetaStructure (Lg : AddSubgroup H) (η : H →+ (_ ⟶ A)) {N} hN (c : H →
  AddChar H R) where
  neg_eq_swap s t : c s (-t) = c t s
  theta_law (m : ℤˣ) s : ∃ Φ : Module.End R _, IsSectionLift N N ((m.1 • 𝟙 A) ≫ translation
    (η s)).left Φ ∧ ∀ t, Φ (coordSection hN t) = c s t • coordSection hN (m.1 • (s + t))
  coordSection_eq_of_mem : ∀ s ∈ Lg, coordSection hN s = coordSection hN 0
  isUnit_card : IsUnit (Nat.card H : R)
  sum_sq_eq_zero [Fintype Lg] : ∀ s ∉ Lg, ∑ l : Lg, c s l ^ 2 = 0

variable {Lg η} {N : LineBundle A.left H} {hN : N.IsLinearSystem} {c} (h :
  IsThetaStructure Lg η hN c) [Finite H] (r : HasConstFunctions A.hom ∧
  span R (range (coordSection hN)) = ⊤) {A'} [AddObj A'] {η'} {N' : LineBundle A'.left H}
  {hN' : N'.IsLinearSystem} {c' : H → AddChar H R} (h' : IsThetaStructure Lg η' hN' c')

include h r h'

omit h'

