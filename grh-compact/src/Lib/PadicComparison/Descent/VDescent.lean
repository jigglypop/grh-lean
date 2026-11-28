import Lib.Cohomology.Etale.RelativeChains
import Lib.PadicComparison.Descent.TestCover

/-! Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

This file: v-covers of perfect rings descend: follow a class by Zorn to a valuation ring. -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section


open RingHom hiding mk
open LinearMap hiding lTensor rTensor mk ker rTensor_tensor
open TensorProduct Ideal Quotient Function ValuationRing Module NeZero Algebra ULift IsLocalRing
  CategoryTheory Limits Functor AlgebraTensorModule ConcreteCategory ObjectProperty H Comparison Ten
  Filter Localization MonoidalCategory Flat WittVector AlgHom
open ModuleCat hiding ofHom
variable {p} [ThePrime p] {S M M' M'' V A} [CommRing S] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup M''] [CommRing V] [CommRing A] (N : Type) [AddCommGroup N] [Module OFlat N]
  [Algebra OFlat S] [Module S M] [Module S M'] [Module S M''] {a b d : PerfectAlg S} (φ :
  b ⟶ d) {C} [Category C] {K n} {Φ : C ⥤ ModuleCat S} {z :
  H K (moduleCoeff (Φ ⋙ tensorWith S M)) n} {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}

/-- 𝔪 ⊗ S is torsion-free, so flat, for reduced S -/
instance MaxIdealTensor.isTorsionFree_of_isReduced [IsReduced S] : IsTorsionFree OFlat (MaxIdealFlat
  ⊗[OFlat] S) := ⟨fun t k ↦ congr(⇑$(lTensor_smul_action ..)).subst ((injective_iff_eq_zero_of_exact
  (lTensor_exact _ (lsmul _ _ t).exact_subtype_ker_map)).2 (ext' fun m ⟨x, h⟩ ↦ by
    obtain ⟨s, k, rfl, n, d, e⟩ := m.exists_smul_eq k.ne_zero
    simp at h
    simp [smul_tmul, IsReduced.eq_zero (s • x) ⟨n + 1, by grind [smul_pow, Algebra.smul_def]⟩]))⟩

local instance : IsScalarTower S S M := inferInstance

/-- For an S-linear map f: M → M' and a functor Φ to S-modules, the induced homomorphism H^n(K,
M ⊗ Φ) → H^n(K, M' ⊗ Φ). -/
def tensorPush := (pushHom K _ _ n).comp (.mk' (fun f ↦ coeffMap (Φ.whiskerLeft
  ((curriedTensor _).map (↟f)) : Φ ⋙ tensorWith S M ⟶ Φ ⋙ tensorWith S M')) (by aesop))

@[simp] lemma tensorPush_comp : tensorPush (g ∘ₗ f) z =
  tensorPush g (tensorPush f z) := by erw [← push_comp]; simp [tensorPush]; rfl

/-- For a map φ: b → d of perfect S-algebras, the functor D ↦ ℤ[Hom(b,D)]/ℤ[maps that factor
through φ] from perfect S-algebras to abelian groups. -/
abbrev relFreeAbOfHom := _root_.relFreeAb (.range (reprMap φ))

instance (priority := low) [Algebra V S] : Algebra V a.1 := .compHom _ (algebraMap V S)

instance [Algebra V S] : IsScalarTower V S a.1 := .of_compHom ..

/-- The functor sending a perfect S-algebra D to D ⊗ N ⊗ 𝔪, tensor products over O^♭ with 𝔪 its
maximal ideal, regarded as an S-module. -/
def perfectAlmostCoeff : PerfectAlg S ⥤ ModuleCat S :=
  .mk _ fun f ↦ ↟(rTensor OFlat (N ⊗[OFlat] MaxIdealFlat) f.1.1.toLinearMap)

variable {N} {z : H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S a.1)) n}

