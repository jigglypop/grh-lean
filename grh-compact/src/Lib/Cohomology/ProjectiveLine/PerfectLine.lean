import Lib.PadicComparison.Descent.VDescent
import Lib.PadicComparison.Crystalline.TestGenericFibre
import Lib.PadicComparison.HodgeTate.HodgeTatePairs

/-! Part of: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p coefficients)
(known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).

This file: Perfected projective line from two perfect discs: tilted cohomology relative to infinity
vanishes. -/

noncomputable section

open AddMonoidAlgebra CategoryTheory Comparison CommAlgCat Function H LinearEquiv NNRat
  TensorProduct PadicTest CategoryTheory.Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

instance {C} [Category C] {F A : AbFunctor C} [HasFlatValues F] [HasFlatValues A] :
  HasFlatValues (abTensor F A) := have := @HasFlatValues.flat; ⟨fun _ ↦ .instTensorProduct⟩

variable {p} [ThePrime p] (S : Type) [AddCommMonoid S] (χ : Multiplicative ℚ →* OFlat) (g : ℚ≥0 →+
  ℚ) (a : ULift.{1} Bool) (B : ULift.{1} Bool → CommAlg OFlat) (ψ :
  _ ⥤ CommAlg OFlat := 𝟭 _) {b b' : CommAlg OFlat}

/-- For an additive commutative monoid S, the monoid algebra O^♭[S], as a commutative
O^♭-algebra. -/
abbrev monoidAlg := CommAlgCat.of OFlat OFlat[S]

/-- For a character χ of ℚ with values in O^♭ and an additive map f: S → ℚ, the O^♭-algebra
endomorphism T^s ↦ χ(f(s)) T^s of O^♭[S]. -/
def charTwist {S} [AddCommMonoid S] (f : S →+ ℚ) : monoidAlg S ⟶ monoidAlg S :=
  ofHom ((AddMonoidAlgebra.lift ..)
  ((algebraMap ..).1.comp (χ.comp f.toMultiplicative) * AddMonoidAlgebra.of ..))

/-- For an additive map g: ℚ≥0 → ℚ, the map of monoid algebras O^♭[ℚ≥0] → O^♭[ℚ] over O^♭
sending T^a to T^{g(a)}. -/
abbrev discToTorus : monoidAlg ℚ≥0 ⟶ monoidAlg ℚ := ofHom (mapDomainAlgHom _ _ g)

/-- Evaluation at T = 0: the O^♭-algebra map from O^♭[ℚ_{≥0}] to b sending T^0 to 1 and T^a to 0
for a > 0. -/
abbrev evalZero b : monoidAlg ℚ≥0 ⟶ b := ofHom
    ((AddMonoidAlgebra.lift ..) ⟨⟨(if · = 1 then 1 else 0), ite_eq_left rfl⟩, by aesop⟩)

/-- The O^♭-algebra O^♭[ℚ] (the torus with all roots of its coordinate) if the lifted Boolean a
is true, and O^♭ itself (a point) if it is false. -/
def pointOrTorus := cond a.1 (monoidAlg ℚ) (.of _ OFlat)

/-- For O^♭-algebras B_i indexed by Bool and an endofunctor ψ of O^♭-algebras (default the
identity), the functor S ↦ ⊔_i Hom(ψ(B_i), S^♭) on p-adic tests. -/
abbrev tiltPointsSum := sigma fun a ↦ tilt ⋙ reprBy (ψ (B a))

/-- The functor S ↦ Hom(ψ(O^♭[ℚ≥0]), S^♭) ⊔ Hom(ψ(O^♭[ℚ≥0]), S^♭) on p-adic tests, ψ an
endofunctor of O^♭-algebras; for ψ the identity (default), two perfect discs. -/
abbrev twoDiscs := tiltPointsSum (fun _ ↦ monoidAlg ℚ≥0) ψ

/-- The map ℤ[torus ⊔ pt] → ℤ[`twoDiscs`] sending t to its inverse on line false minus t on line
true, and pt to the origin of the line false. -/
abbrev gluing : freeAb (tiltPointsSum pointOrTorus ψ) ⟶ freeAb (twoDiscs ψ) :=
  freeAb.desc (fun | _, ⟨⟨true⟩, t⟩ => .of ⟨⟨false⟩, ⟨ψ.map (discToTorus (-coeHom)) ≫ t.1⟩⟩ - .of ⟨⟨true⟩,
       ⟨ψ.map (discToTorus coeHom) ≫ t.1⟩⟩ | _, ⟨⟨false⟩, t⟩ => .of ⟨⟨false⟩, ⟨ψ.map (evalZero _) ≫ t.1⟩⟩) (by bound)

@[simp] lemma evalZero_comp g : evalZero b ≫ g = evalZero b' := by aesop

variable (X : PadicTest ⥤ _ := pointFunctor _) {B : ULift.{1} Bool → CommAlg OFlat} (Δ : ∀ b,
  B b ⟶ B b)

@[simp] lemma charTwist_comp_evalZero : charTwist χ g ≫ evalZero b =
  evalZero b := by ext; simp_all [charTwist]

@[reassoc] lemma charTwist_comp_discToTorus : charTwist χ g ≫ discToTorus g =
  discToTorus g ≫ charTwist χ (.id _) := by ext; simp [charTwist]

instance : Mono gluing := have I : Epi (discToTorus coeHom) := ⟨fun x y h ↦ hom_ext (algHom_ext'
         (MonoidHom.ext fun s ↦ mabs_mem_iff (H := MonoidHom.eqLocus ..).1
         (by simpa [mabs] using! congr($h (single s.nnabs 1)))) (by ext))⟩
  (NatTrans.mono_iff_mono_app _).2 fun c ↦ SplitMono.mono ⟨AddCommGrpCat.ofHom
         (FreeAbelianGroup.lift fun ⟨⟨b⟩, ⟨t⟩⟩ ↦
    .of ⟨⟨false⟩, ⟨_root_.structureMap⟩⟩ - cond b (Function.extend (discToTorus coeHom ≫ ·)
    (.of ⟨⟨true⟩, ⟨·⟩⟩) 0 t) 0), by dsimp [freeAb, AddCommGrpCat.free]; ext ⟨⟨⟨⟩⟩⟩ <;>
    simp [freeAb.desc, freeAb, Injective.extend_apply I.1] <;> rcongr⟩

