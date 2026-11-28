import Lib.Shimura.Deformation.DrinfeldLifting
import Lib.Shimura.TraceFormula.MarkedEqDefinite

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Transfer of eigensystems between inner forms of a unitary group differing at a real place
(known result; see Lib.Shimura.Transfer.PELDataExistence).

This file: Reduced closures of points; free finite group actions are étale; Galois covers
generically smooth. Lefschetz local terms of Hecke correspondences rewritten as a sum over marked
pairs. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits RingHom Over Set Scheme IsArtinianRing Pi pullback
  CommRingCat Ideal Quotient Algebra TensorProduct Function Finset Module Spec OverMorphism
  FormallyUnramified LocallyQuasiFinite IsOpenImmersion IsLocalization IsIntegralClosure Fint
variable {S} {b : Spec ⟨ℂ⟩ ⟶ S} {J A : Type} [Finite J] {Z : J → _} (F : ∀ j, A → (Over.mk b ⟶ Z j))

/-- A reduced closed subscheme W of the product over S of the Z_j, with complex points over b
lifting the tuples (F j a)_j and dense in W: their reduced closure. -/
structure ReducedClosure where
  W : _
  incl : W ⟶ ∏ᶜ Z
  point _a : _ ⟶ W
  point_incl a : point a ≫ incl = lift (F · a)
  isClosedImmersion : IsClosedImmersion incl.left
  isSeparatingFamily : IsSeparatingFamily (point · |>.left)

attribute [instance] ReducedClosure.isClosedImmersion

variable {F} (C : ReducedClosure F) {J' Z' F'} [Finite J'] {C' : @ReducedClosure S b J' A _ Z' F'}

instance : IsReduced C.W.left := C.isSeparatingFamily.1

/-- The morphism from the closed subscheme W to the factor Z_j: the inclusion into the product
followed by the j-th projection. -/
def ReducedClosure.proj j := C.incl ≫ Pi.π Z j

@[simp] lemma ReducedClosure.point_comp_proj a j : C.point a ≫ C.proj j =
  F j a := by simp [proj, reassoc_of% point_incl]

instance : Nonempty (ReducedClosure F) := (exists_reduced_closure _).elim fun _ ⟨i, _, c, h, r⟩ ↦
  ⟨.mk (i ≫ _), homMk i, fun a ↦ homMk _ (by simp [reassoc_of% h]), (ext <| h ·), c, r⟩

variable {R : CommRingCat} {W Z : Over (Spec R)} [IsProper W.hom] [IsSeparated Z.hom]
  {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* End W}

attribute [local instance 10] Quotient.field rightAlgebra finitePresentation_of_projective
  IsFinite.of_isProper_of_locallyQuasiFinite finite_of_free

open NumberField Matrix Polynomial LinearMap Nat ModuliPoint QuotientAddGroup
variable {E} [Field E] [CMBase E] {d₀ n} [Fintype n] [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν} {R :
  _} (X : Model n d₀ 𝔑 ν R) [Nonempty n]

attribute [local simp] mul_assoc ratConj_eigenReflection isLevelIso_iff map_smul'
  Matrix.map_sub prod_ne_zero_iff
  eval_prod eval_multiset_prod charpoly_map det_one_sub_smul_eq_prod_roots Nat.card_pi
