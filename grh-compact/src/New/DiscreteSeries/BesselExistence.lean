import Lib.General.Algebra.ZerosCostDegree
import Lib.DiscreteSeries.Bessel.RealMeasures
import New.RealPlace.CellNeighbourhood
import New.DiscreteSeries.TwoFactorSetup

/-! Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Record tying a Bessel system to its weight, degree and discrete series projector. Point
of controlled size, from Lagrange weights, where the Bessel phases cancel. A discrete series Bessel
function explicitly large at a point where phases cancel. -/

open Matrix

/-- A fixed unitary matrix p with pᴴJ₁p the diagonal matrix of the signs ε, where J₁ =
`Shape.J₁`. -/
class Frame (𝔰 : Shape) (ε :
  outParam _) extends SignFrame 𝔰.J₁ ε where mem_unitary : p.1 ∈ unitary _

/-- B has type (l, kw): degree given by Weyl's dimension formula for l, full function transforming
under U(κ) by weight kw and fixed by right integration against `dsKernel` ε l. -/
structure Filling.IsBessel {𝔰 ε b f} [Frame 𝔰 ε] (B : BesselSystem 𝔰 b f) (l : HCParam ε) kw where
  deg_eq : B.deg = weylDimensionPoly l
  equiv_schur : letI V := WeylIndex 𝔰.κ fun _ : Unit ↦
      kw; ∃ (A : Matrix V ..) (A' : Matrix B.I V ℂ), A * A' = 1 ∧ A' * A = 1 ∧ ∀ g y,
      A *ᵥ B.W .full (toBesselH 𝔰 1 g * y) = (schur _ fun _ ↦ gᵀ)ᵀ *ᵥ A *ᵥ B.W .full y
  kernel_fix y i : ∫ x, l.dsKernel x * B.W .full (y * frameEquiv.symm x) i = B.W .full y i

open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)

/-- The group S = H𝖴 as a graph: the pairs (g, h) in G₁ × U(κ) with h⁻¹g in the unipotent group
𝖴, h embedded in G₁ by `embedH`. -/
noncomputable def Shape.besselGraph : Subgroup (𝔰.G₁ × U (1 : Matrix 𝔰.κ _ ℂ)) := .ofDiv
    {s | (embedH s.2)⁻¹ * s.1 ∈ besselU} ⟨1, by simp⟩ fun _ a t b ↦ by
  simpa [mul_assoc] using (besselS_le_normalizer_besselU
    (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem t.2)) _).1 (mul_mem a (inv_mem b))

instance : IsClosed (SetLike.coe 𝔰.besselGraph) :=
  (isClosed_of_entries_eq_one mem_besselU).preimage_of_continuous

attribute [simp] ofDiv

/-- The homeomorphism 𝖴 × U(κ) → S (S = `Shape.besselGraph`) sending (u, h) to the pair (hu, h). -/
@[simps!] noncomputable def Shape.besselGraphChart :=
  (.mk ⟨fun q ↦ ⟨(embedH q.2 * q.1.1, q.2), by simp [besselGraph]⟩,
  fun s ↦ (⟨_, s.2⟩, s.1.2), by simp_intro _, by simp_intro _⟩ : besselU × _ ≃ₜ 𝔰.besselGraph)

/-- The measure on S = `Shape.besselGraph` that is the image, under (u, h) ↦ (hu, h), of the
product of `Shape.besselHaar` on 𝖴 and the compact dual measure on U(κ). -/
noncomputable def Shape.besselGraphMeasure := (𝔰.besselHaar.prod volume).map 𝔰.besselGraphChart

instance : 𝔰.besselGraphMeasure.IsOpenPosMeasure :=
  𝔰.besselGraphChart.2.isOpenPosMeasure_map 𝔰.besselGraphChart.surjective

instance Shape.besselGraphMeasure_finiteOnCompacts :
  IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure := Measure.IsFiniteMeasureOnCompacts.map ..

instance Shape.besselGraphMeasure_isMulRightInvariant : 𝔰.besselGraphMeasure.IsMulRightInvariant :=
  ⟨(reindex_equiv 𝔰.besselGraphChart).1.2 fun t ↦ ((𝔰.besselGraphChart.measurable.measurePreserving
  _).of_semiconj (((measurePreserving_conj_bessel mem_besselU besselS_le_normalizer_besselU
  (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem t.2⁻¹))).mul_right _ t.1).prod
  (measurePreserving_mul_right _ t.2)) (by intro; ext1; simp; group) (by fun_prop)).2⟩

variable {𝔰} (s : 𝔰.besselGraph) {x : 𝔰.G₁} {ε} [p : Frame 𝔰 ε]

@[simp] lemma besselGraph_fst_mem_besselS : s.1.1 ∈ besselS := mem_besselS.2 ⟨_, inv_mem s⁻¹.2,
  embedH s.1.2, by simp⟩

attribute [local simp] FI.level forall_fin_succ' BlockTriangular inclMatrix val_toBesselH_apply_coe

/-- W is a Bessel function for rep with W∗(deg_λ ψ) = W, W(x) ≠ 0, and for all y: ‖W(y)‖ ≤ ∫_S
|ψ(x⁻¹sy)| dν, ∫_S (2/‖p⁻¹x⁻¹syp‖)^{8r²+1} dν ≤ P‖W(x)‖, ψ = `HCParam.psiInFrame`,
ν = `Shape.besselGraphMeasure`. -/
structure HasPeakAt {I} [Fintype I] (l : HCParam ε) rep W x P extends IsBesselFunction (I :=
  I) rep W where
  (convolve_eq : convolve W (l.formalDegree * l.psiInFrame ·) = W) (apply_ne_zero : W x ≠ 0)
  enorm_le y : ‖W y‖ₑ ≤ ∫⁻ s, ‖l.psiInFrame (x⁻¹ * (s.1.1 * y))‖ₑ ∂𝔰.besselGraphMeasure
  lintegral_le y : ∫⁻ s, .ofReal ((2 / ‖(frameEquiv (x⁻¹ * (s.1.1 * y))).1.1‖) ^
    (8 * 𝔰.r ^ 2 + 1)) ∂𝔰.besselGraphMeasure ≤ .ofReal P * ‖W x‖ₑ

open ContinuousLinearMap ENNReal HCParam InnerProductSpace
