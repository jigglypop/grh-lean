import Lib.Cohomology.Hodge.HodgeSite
import Lib.General.Geometry.ProperSchemes

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Smooth proper schemes are separated functors with finite étale atlases and affine
covers. -/

open CategoryTheory AlgebraicGeometry Limits PrimeSpectrum Spec pullback Over Category RingHom
  CommAlgCat HasRingHomProperty ULift


variable {k} [CommRing k] {R : CommRingCat} [Algebra R k] {W}

attribute [local simp] map_inj ConcreteCategory.hom_ext_iff landsIn_opensRange
attribute [local simp ←] Spec.map_comp

instance isSepFunctor_algPoints [IsProper W.hom] : IsSepFunctor (algPointsOf k R W) :=
  ⟨fun _ ⟨x⟩ _ ↦ ((isProperOver_pointsToBase
  W.hom).1 _ ⟨x.1⟩ ⟨_⟩).imp fun _ h _ _ ↦ by erw [up_inj, OverMorphism.ext_iff, ← up_inj, h]; rfl⟩

/-- If every ring ι(c) satisfies `IsComparableRing`, the points of a proper R-scheme W on these
rings are the restriction of a separated functor onto which the points of one affine scheme
surject at every ι(c) (`IsAffinelyCovered`). -/
lemma isAffinelyCovered_algPoints {C} [Category C] {ι : C ⥤ CommAlg k} (h : ∀ c,
  IsComparableRing (@id (ι c))) W [IsProper W.hom] : IsAffinelyCovered ι (algPointsOf k R W) :=
  (exists_finiteType_atlas (snd ..)).elim
  fun T ⟨t, _, H⟩ ↦ (map_surjective (t ≫ snd ..)).elim fun ρ E ↦ let := ρ.hom.toAlgebra
  ⟨isSepFunctor_algPoints, _,
    ⟨homMk _ (by erw [assoc, condition, ← reassoc_of% E, ← map_comp]; rfl)⟩,
    fun c x ↦ (H _ (h c) (lift _ _ (x.1.w.trans (map_comp (CommRingCat.ofHom _) _)))).elim fun u e ↦
    ⟨⟨ofHom ⟨u.1, by simpa [← E] using! (e =≫ _).trans (lift_snd ..)⟩⟩,
    by exact congr(⟨$(OverMorphism.ext ((e =≫ _).trans (lift_fst ..)))⟩)⟩⟩
