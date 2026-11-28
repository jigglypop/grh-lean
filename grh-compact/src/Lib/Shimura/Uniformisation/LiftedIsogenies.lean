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

/-- Rigidity: over a local noetherian ring, let x₁ be a pull-back of a rigid object and j: x₁ →
x₂ an O_E-linear homomorphism respecting structure maps from O_E, pairing and level points.
Then x₁ and x₂ have the same point of the base, and j commutes with the projections to the
family. -/
lemma ThetaObject.IsRigid.eq_of_hom (hx : x.IsRigid) {x₁ x₂ : ThetaObject X (Spec ⟨B⟩)} {b} (hb :
  x₁.IsPullbackAlong b x) (hρ : x₁.baseHom = x₂.baseHom) j [hl : IsLinear j] (hN : ∀ ⦃T⦄ y z,
  x₁.lineBundle.picClass.pairing (T := T) y z = x₂.lineBundle.picClass.pairing (y ≫ j)
  (z ≫ j)) (hη : ∀ l, x₁.levelPoints l ≫ j = x₂.levelPoints l) : x₁ = x₂ ∧
  j.left ≫ x₂.toFamily.left = x₁.toFamily.left := by
  have e := x₁.obj_isThetaStructure.pull_eq_of_picClass_eq (hx hb) x₂.obj_isThetaStructure
    D.odd_card j (by tauto) ((x₁.hasClassLaws.2 0
    (𝟙 _)).2.trans (by simpa [*] using! (x₂.hasClassLaws.2 0 j).2.symm))
  have := X.eq_of_list_eq _ _ (by simpa [baseHom, specMap] using congr(specMap $hρ)) (by simp_all
    [← levelPoints_comp_toFamily, ← hη, lineBundle])
  use this, X.embeds.ext e (by aesop)

open DualNumber

variable [IsAlgClosed k] {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x₀ : ThetaObject Y _} {x :
  ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))} {x'}
  {hq : IsPullbackAlong (sqZeroReduction k k) x₀ x} {hq' : IsPullbackAlong _ x₀ x'} (f)
  [IsAdditive f] {a : 𝓞 E} (hf : hq.schemeMap ≫ f = a • hq'.schemeMap) [Fact (ringChar k).Prime]

instance : Module.Finite k k[ε] := .prod

include hf
