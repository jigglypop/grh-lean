import Lib.PadicHodge.WachGamma.Letters

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Kisin module of a crystalline lattice: frame, finite height, divisibility tests,
spanning by nearly invariant vectors. -/

open Algebra Algebra.TensorProduct Module _root_.TensorProduct FaithfulSMul Finset LinearMap Matrix
  MulSemiringAction Pointwise Submodule algebraMap Lift.Chart

namespace Lift.KummerChart.JumpLattice

attribute [-instance] Bialgebra.toAlgebra NormedAlgebra.toAlgebra NormedSpace.toModule

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L : JumpLattice O}

lemma exists_functional_extend (f : _ →ₗ[ℤ_[p]] BdR) : ∃ μ :
    L.Functional, ∀ t, μ (.mk 1 t) = f t := (exists_extend_of_notMem (p := ⊥) 0 (@NeZero.one _ _ (by
  apply_rules [nontrivial_of_algebraMap_injective_of_isDomain, algebraMap_injective])).1 f).rec
  fun Ψ h ↦ ⟨AlgebraTensorModule.lift ((liftBaseChangeEquiv BdR).2 Ψ), by bound⟩

attribute [-simp] LinearMap.map_smul_of_tower map_one map_smul

attribute [local simp ←] IsScalarTower.algebraMap_apply

attribute [local simp] Fintype.linearCombination_apply Function.comp_def S_smul basisValues
  frobGroup_smul_smul phiInvToBdR mulVec
  vecMul MonoidHom.map_one Prod.mk_one_one RingHom.map_one mul_smul dotProduct

lemma equivariant_iff_basisValues {μ g A μ'} (hA : IsUnit A) (H :
  (repMatrix L.ρ (finBasis ..) g).map (↑) * A.map (toGp g • ·) = A) : (∀ t, μ' (.mk 1 (L.ρ g t)) =
  toGp g • μ (.mk 1 t)) ↔ basisValues μ' ᵥ* A = toGp g • basisValues μ ᵥ* A := by
  erw [(funext ((toRingHom ..).map_vecMul A _) : toGp g • _ ᵥ* A = _), ← congr(_ ᵥ* $H),
    ← vecMul_vecMul, (vecMul_injective_of_isUnit (hA.map (toRingHom ..).mapMatrix)).eq_iff]
  simpa [funext_iff, repMatrix, toMatrixAlgEquiv_apply, ← smul_def', ← commutes,
    ← map_smul_of_tower, ← map_sum, -LinearMap.map_smulₛₗ] using ⟨by tauto, fun h t ↦ by
    simpa [inv_smul_eq_iff] using apply_eq_of_mem_fracSpan (conjForm μ' g) μ (funext (by simp [h]))
      (le_saturateBy (mk_one_mem_ainfLattice t))⟩

lemma kisinAinf_le_fracSpan : L.kisinAinf ≤ L.fracSpan := fun _ ⟨⟨_, ⟨_, rfl⟩, h⟩, _⟩ ↦
  ⟨_, by simp, h⟩

instance : IsTorsionFree Ainf L.Ambient := .trans_faithfulSMul _ WittCFlat (_ ⊗ _)

/-- Frame theorem, h the least bound of |jumps|: M = A_inf N, τ^h M ⊂ A_inf⊗L, τ^h(A_inf⊗L) ⊂ M,
E^h φN ⊂ N. Also: S-linear maps A_inf → S keep relations, crystalline forms test
divisibility in M, and for 3e ≤ p^l, eA ≤ p^l δ the vectors invariant modulo t^A span the
`valueFieldPoints` of φ^l(M) up to p^{4δ}.

Known result: Kisin lattice (Breuil–Kisin module) of a crystalline lattice. -/
axiom frame_theorem : ((∀ (f : _ →ₗ[k.S] k.S) {ι : Type} [Fintype ι] (v : ι → _) (c : ι → Ainf),
  (∀ i, v i ∈ L.valueFieldPoints fracSpan) → ∑ i, c i • v i = 0 → ∑ i, f (c i) • v i = 0) ∧ (∀ l A
  δ, 3 * k.e ≤ p ^ l → k.e * A ≤ p ^ l * δ → ∀ x ∈ L.valueFieldPoints (frobKisinAinf l), p ^ (4 * δ)
  • x ∈ span k.S {y ∈ L.valueFieldPoints (frobKisinAinf l) | ∀ μ ∈ forms, ∀ g : Γ', toGp g.1 • μ y -
  μ y ∈ hodgeFil A}) ∧ L.kisinAinf = span _ L.kisinModule ∧ (∀ μ ∈ crysForms, ∀ y ∈ L.kisinModule,
  ∃ s ∈ k.bicommutant, k.E.1 ^ L.jumpBound • μ y = algebraMap _ _ s) ∧ ∀ d, (∀ {m r}, ainfToBPlus
  d ∣ ainfToBPlus (k.E.1 ^ m * r) → d ∣ r) → ∀ x ∈ kisinAinf, (∀ μ ∈ L.crysForms, k.E.1 ^
  (2 * L.jumpBound) • μ x ∈ BPlus ∙ algebraMap _ _ d) → x ∈ d • kisinAinf) ∧ (∀ x ∈ kisinAinf, tau ^
  L.jumpBound • x ∈ L.ainfLattice) ∧ (∀ x ∈ ainfLattice, tau ^ L.jumpBound • x ∈ L.kisinAinf) ∧
  ∀ x ∈ L.kisinModule, k.frobEUnit 0 ^ L.jumpBound • FrobGroup.φ • x ∈ kisinModule
