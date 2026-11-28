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

