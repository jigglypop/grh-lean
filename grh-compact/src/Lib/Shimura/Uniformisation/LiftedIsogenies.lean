import Lib.Shimura.Deformation.DrinfeldLifting
import Lib.Shimura.Uniformisation.ModelAlongArc

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

Part of: Deformations of the PEL object have at most n-1 parameters (known result; see
Lib.Shimura.Deformation.TangentBound).

This file: Every full complex PEL abelian variety is uniformised by a frame and reflection.
Polarisation kernel has no p-part; maps respecting level and pairing are identity. Lifts of
multiplications are isogenies that keep the pairing; division of lifts. -/
seal Finset.univ Finset.sum Finset.prod

open Algebra ThetaObject AlgebraicGeometry CategoryTheory Complex Finset FourierTransform
  IsArtinianRing LinearMap Matrix NumberField OrzechProperty Category MorphismProperty
  CategoryTheory.Over NumberField.RingOfIntegers

variable {E k B : Type} [Field E] [CMBase E] {D : PEL E} [Field k] {Z σ} {X : ThetaFamily D Z σ}
  {x : ThetaObject X (Spec ⟨k⟩)} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

open DualNumber

variable [IsAlgClosed k] {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x₀ : ThetaObject Y _} {x :
  ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))} {x'}
  {hq : IsPullbackAlong (sqZeroReduction k k) x₀ x} {hq' : IsPullbackAlong _ x₀ x'} (f)
  [IsAdditive f] {a : 𝓞 E} (hf : hq.schemeMap ≫ f = a • hq'.schemeMap) [Fact (ringChar k).Prime]

instance : Module.Finite k k[ε] := .prod

include hf

