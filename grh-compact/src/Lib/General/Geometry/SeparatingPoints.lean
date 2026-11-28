import Lib.Shimura.Uniformisation.HolomorphicFamily

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Very general point of a holomorphic family by Baire; countable residue fields.
Schematically dense complex points determine functions, morphisms and maps to projective space. -/

open CategoryTheory AlgebraicGeometry IsLocalRing PointFn Algebra Spec Limits Set Over LineBundle
  equalizer
variable {P} [FinComplexSpace P] {U : Set P} {X R} (s :
  X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
include s

omit s
variable {Z ι} {X Y S : Scheme} {ξ : Z → (_ ⟶ X)} {η : Z → (Spec _ ⟶ S)} [Finite ι] {v : Z → ι → ℂ}

lemma IsDenseFamily.surjective (h : IsDenseFamily ξ) f [@UniversallyClosed Y X f] (y : Z → _) (H :
  ∀ z, y z ≫ f = ξ z) :
  Surjective f := ⟨isClosed_property h f.isClosedMap.isClosed_range (⟨_, congr($(H ·) _)⟩)⟩

namespace IsSeparatingFamily

/-- Let the complex points ξ_z of X be separating (`IsSeparatingFamily`). Two functions regular on
an open U that agree at all ξ_z lying in U agree at every ring-valued point of U. -/
lemma pointFn_ext (hξ : IsSeparatingFamily ξ) {U f g} (hf : IsRegularOn f U) (hg : IsRegularOn g U)
  (h : ∀ z, LandsIn (ξ z) U → f _ (ξ z) = g _ (ξ z)) A t : LandsIn t U → f A t = g A t :=
  by_contra fun _ ↦ have ⟨_, x⟩ := hξ.2.exists_mem_open (X.basicOpen (hf.exists_ofSection.choose -
    hg.exists_ofSection.choose)).2 (by simp [nonempty_iff_ne_empty, hξ.1]; grind)
  by grind [landsIn_iff_mem.2 x, landsIn_basicOpen, ofSection_eq, LandsIn.mono, X.basicOpen_le,
    isUnit_iff_ne_zero]

variable {X G : Over S} {e : ∀ z, mk (η z) ⟶ X} (he : IsSeparatingFamily (e · |>.left)) {p : ∀ z,
  mk (η z) ⟶ G}
include he

lemma hom_ext [IsSeparated G.hom] {f g : X ⟶ G} (h : ∀ z, e z ≫ f = e z ≫ g) : f = g := have := he.1
  have := he.2.surjective _ _ (congr($(lift_ι _ <| h ·).1))
  by ext; exact ext_of_isDominant_of_isSeparated G.hom (by simp) _ congr($(condition f g).1)

/-- Let e_z, p_z be complex points of S-schemes X, G over the same η_z, with X reduced and the e_z
dense. If a linear system W on X and a projective embedding M of G give e_z, p_z the same
homogeneous coordinates, then some S-morphism d : X → G has d∘e_z = p_z and d^*M = W. -/
lemma exists_map_of_coords {W M} (hW : IsLinearSystem W) (hM : IsProjEmbedding M G.hom) (h : ∀ z,
  W.IsHomogCoords (e z).1 (v z)) (k : ∀
  z, M.IsHomogCoords (p z).1 (v z)) : ∃ d, (∀ z, e z ≫ d = p z) ∧ M.pull d.left = W := by
  obtain ⟨⟨f, b, rfl⟩, ⟨_, D⟩, j, _, a, rfl⟩ := hW.exists_hom_projSpace X.hom,
    he, hM.exists_isClosedImmersion
  have E z : _ ≫ j = _ ≫ f := isProjEmbedding_projSpace.eq_of_isHomogCoords (by aesop) (k z) (h z)
  obtain ⟨d, rfl⟩ :=
    exists_lift_of_dense_preimage j f (D.mono (forall_mem_range.2 (⟨_, congr($(E ·) _)⟩)))
  exact ⟨homMk d, by simp_all [OverMorphism.ext_iff, ← cancel_mono j]⟩
