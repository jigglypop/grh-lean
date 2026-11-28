import New.Filling.LinkPairing

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Frames with equal Gram block and congruent middle parts are lattice translates. Volume
weight for the Schur test, dominated by a kernel with Hua-type integral bound. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

open Fin ENNReal Finset MatMul Matrix Pointwise Submodule

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {γ j c}

attribute [-simp] MulMemClass.coe_mul Nat.cast_mul Subgroup.coe_mul

attribute [local simp] gIdele_val mulVec Matrix.mul_apply splitGram frameGram middleGram
  Units.smul_def dotProduct funext_iff mul_pow

end Filling

open Fintype MeasureTheory Real ComplexOrder Norms.L2Operator IsHermInvolution
variable {𝔰 : Shape} (γ : 𝔰.G₁)

/-- The volume Δ(γ) = |det ⟨v_a, γ⁻¹f_b⟩|, Euclidean products, for the basis v = (e₁ − e*₁, …,
e_ϱ − e*_ϱ, 2z) of a maximal negative subspace. -/
def frameVolume := ‖(((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * γ⁻¹.1.1 * 𝔰.frameCols).det‖

/-- For γ in G₁, the κ × (ϱ+1) complex matrix whose columns are the X₀-components of the images
γe₁, …, γe_ϱ, γz of the frame vectors. -/
def frameX₀Part := 𝔰.definiteColsᴴ * γ.1.1 * 𝔰.frameCols

attribute [local simp] Matrix.mul_apply inclMatrix_gram_mul_eq_zero frameVolume castLE_injective
  ne_of_gt abs_of_pos frameGram
  inclMatrix_gram_mul_eq_self inclMatrix_gram_eq_zero forall_fin_succ' frameX₀Part

attribute [local simp ←] conjTranspose_submatrix

/-- The volume Δ on G₁ is left invariant under 𝖴⁰: for u in the subgroup 𝖴⁰ of the Bessel
unipotent group fixing every frame vector, and any y in G₁, Δ(uy) = Δ(y). -/
lemma frameVolume_mul_left (hu : γ ∈ besselU0) y : frameVolume (γ * y) = frameVolume y := by
  cases mem_besselU0_iff_unipotentOf.1 (inv_mem hu)
  simp [val_unipotentOf_coe, *]

@[fun_prop] lemma continuous_frameVolume : Continuous (@frameVolume 𝔰) := by fun_prop [frameVolume]
