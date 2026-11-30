-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_Space
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.MellinTransform

/-!
# `H_*` 의 로그 좌표와 멜린–플랑슈렐 등거리

`H_* = L²((0, ∞), dr / r²)` 를 로그 좌표 `r = e^u` 로 `L²(ℝ)` 에 등거리로 옮기고, 그 뒤에 Mathlib 의 `L²`
푸리에 변환 (플랑슈렐 정리, `Lp.fourierTransformₗᵢ`) 을 붙인다. 이름공간은
`Gear.PD.Ch2.RH.MellinPlancherel` 이다.

* `rep f`: `f ∈ H_*` 의 가측 대표. `logFun F u = e^{-u/2} F(e^u)`.
* `volume_exp_preimage_eq_zero`, `ae_comp_exp`: `dr / r²` 의 영집합을 `u ↦ e^u` 로 당기면 르베그 영집합이다.
* `integral_norm_logFun_sq`: `∫ ‖logFun (rep f) u‖² du = ‖f‖²`.
* `logIso : H_* →ₗᵢ[ℂ] L²(ℝ)`, `logIso f = [logFun (rep f)]`.
* `mellinPlancherel = 𝓕 ∘ logIso : H_* →ₗᵢ[ℂ] L²(ℝ)`, `norm_mellinPlancherel`, `inner_mellinPlancherel`.
* `fourier_logFun_eq_mellin`: 점마다 `𝓕 (logFun F) ξ = mellin F (-1/2 - 2π i ξ)`.
-/

section

namespace Gear.PD.Ch2.RH.MellinPlancherel

open Gear.PD.Ch2.RH MeasureTheory Set Real FourierTransform
open scoped ENNReal NNReal ComplexConjugate

/-! ## 가측 대표와 로그 좌표 -/

/-- `f ∈ H_*` 의 가측 대표. -/
noncomputable def rep (f : Hstar) : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f

theorem coeFn_ae_eq_rep (f : Hstar) : (f : ℝ → ℂ) =ᵐ[muStar] rep f :=
  (Lp.aestronglyMeasurable f).ae_eq_mk

theorem stronglyMeasurable_rep (f : Hstar) : StronglyMeasurable (rep f) :=
  (Lp.aestronglyMeasurable f).stronglyMeasurable_mk

theorem memLp_rep (f : Hstar) : MemLp (rep f) 2 muStar :=
  (Lp.memLp f).ae_eq (coeFn_ae_eq_rep f)

theorem toLp_rep (f : Hstar) : (memLp_rep f).toLp (rep f) = f :=
  Lp.ext ((memLp_rep f).coeFn_toLp.trans (coeFn_ae_eq_rep f).symm)

/-- 로그 좌표의 함수 `u ↦ e^{-u/2} F(e^u)`. -/
noncomputable def logFun (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (-u / 2) : ℝ) : ℂ) * F (Real.exp u)

/-! ## 영집합의 당김 -/

/-- `dr / r²` 의 가측 영집합을 `u ↦ e^u` 로 당기면 르베그 영집합이다. -/
theorem volume_exp_preimage_eq_zero {N : Set ℝ} (h0 : muStar N = 0) :
    volume (Real.exp ⁻¹' N) = 0 := by
  have h1 : volume (N ∩ Ioi 0) = 0 := by
    have hmeas : AEMeasurable (fun r => (dens r : ℝ≥0∞)) (volume.restrict (Ioi (0 : ℝ))) :=
      (measurable_coe_nnreal_ennreal.comp measurable_dens).aemeasurable
    rw [muStar, withDensity_apply_eq_zero' hmeas, Measure.restrict_apply' measurableSet_Ioi] at h0
    have hsub : N ∩ Ioi 0 ⊆ ({x | (dens x : ℝ≥0∞) ≠ 0} ∩ N) ∩ Ioi 0 := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx.2
      refine ⟨⟨?_, hx.1⟩, hx.2⟩
      show (dens x : ℝ≥0∞) ≠ 0
      rw [ne_eq, ENNReal.coe_eq_zero, dens, Real.toNNReal_eq_zero, not_le]
      exact inv_pos.mpr (pow_pos hx0 2)
    exact measure_mono_null hsub h0
  have h2 : Real.exp ⁻¹' N = Real.log '' (N ∩ Ioi 0) := by
    ext u
    constructor
    · intro hu
      exact ⟨Real.exp u, ⟨hu, Real.exp_pos u⟩, Real.log_exp u⟩
    · rintro ⟨x, ⟨hxN, hx0⟩, rfl⟩
      show Real.exp (Real.log x) ∈ N
      rw [Real.exp_log hx0]
      exact hxN
  rw [h2]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (Real.differentiableOn_log.mono fun x hx => ne_of_gt hx.2) h1

theorem ae_comp_exp {p : ℝ → Prop} (h : ∀ᵐ x ∂muStar, p x) :
    ∀ᵐ u ∂(volume : Measure ℝ), p (Real.exp u) := by
  rw [ae_iff] at h ⊢
  exact volume_exp_preimage_eq_zero h

theorem comp_exp_ae_eq {F G : ℝ → ℂ} (h : F =ᵐ[muStar] G) :
    (fun u => F (Real.exp u)) =ᵐ[volume] (fun u => G (Real.exp u)) :=
  ae_comp_exp h

/-! ## 노름의 등식 -/

theorem norm_logFun_sq (F : ℝ → ℂ) (u : ℝ) :
    ‖logFun F u‖ ^ 2 = Real.exp u * ((Real.exp u ^ 2)⁻¹ * ‖F (Real.exp u)‖ ^ 2) := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have h1 : Real.exp (-u / 2) ^ 2 = Real.exp u * (Real.exp u ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * (-u / 2) = -u := by push_cast; ring
    rw [h2, Real.exp_neg]
    field_simp
  rw [logFun, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    h1]
  ring

theorem integrableOn_weighted_sq (f : Hstar) :
    IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹ * ‖rep f r‖ ^ 2) (Ioi 0) := by
  have h := (memLp_two_iff_integrable_sq_norm (memLp_rep f).aestronglyMeasurable).mp (memLp_rep f)
  rw [muStar, integrable_withDensity_iff_integrable_smul measurable_dens] at h
  refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
  rw [NNReal.smul_def, smul_eq_mul, dens_coe_real]

theorem memLp_logFun (f : Hstar) : MemLp (logFun (rep f)) 2 (volume : Measure ℝ) := by
  have hc : Continuous fun u : ℝ => ((Real.exp (-u / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_neg.div_const 2))
  have hF : AEStronglyMeasurable (fun u : ℝ => rep f (Real.exp u)) volume :=
    ((stronglyMeasurable_rep f).comp_measurable Real.measurable_exp).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (logFun (rep f)) volume :=
    hc.aestronglyMeasurable.mul hF
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have h := (integrable_comp_exp (fun r : ℝ => (r ^ 2)⁻¹ * ‖rep f r‖ ^ 2)).mpr
    (integrableOn_weighted_sq f)
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [smul_eq_mul]
  rw [norm_logFun_sq]

theorem norm_toLp_sq {G : ℝ → ℂ} (hG : MemLp G 2 (volume : Measure ℝ)) :
    ‖hG.toLp G‖ ^ 2 = ∫ u, ‖G u‖ ^ 2 := by
  have h1 : inner ℂ (hG.toLp G) (hG.toLp G) = ((‖hG.toLp G‖ : ℝ) : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [L2.inner_def] at h1
  have h2 : ∫ a, inner ℂ ((hG.toLp G : ℝ → ℂ) a) ((hG.toLp G : ℝ → ℂ) a)
      = ∫ a, ((‖G a‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp] with a ha
    rw [ha, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [h2, integral_complex_ofReal] at h1
  exact_mod_cast h1.symm

/-- **로그 좌표의 노름.** `∫ ‖e^{-u/2} f(e^u)‖² du = ‖f‖²`. -/
theorem integral_norm_logFun_sq (f : Hstar) :
    ∫ u, ‖logFun (rep f) u‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : inner ℂ f f = ((‖f‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K f
  have h2 := inner_toLp_toLp (memLp_rep f) (memLp_rep f)
  rw [toLp_rep] at h2
  rw [h2] at h1
  have h3 : ∫ r in Ioi (0 : ℝ), (((r ^ 2)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (rep f r) * rep f r)
      = ∫ r in Ioi (0 : ℝ), (((r ^ 2)⁻¹ * ‖rep f r‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    beta_reduce
    rw [Complex.conj_mul']
    push_cast
    ring
  rw [h3, integral_complex_ofReal] at h1
  have h4 : ∫ r in Ioi (0 : ℝ), (r ^ 2)⁻¹ * ‖rep f r‖ ^ 2 = ∫ u, ‖logFun (rep f) u‖ ^ 2 := by
    have h5 := integral_comp_exp (fun r : ℝ => (r ^ 2)⁻¹ * ‖rep f r‖ ^ 2)
    rw [← h5]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [smul_eq_mul]
    rw [norm_logFun_sq]
  rw [← h4]
  exact_mod_cast h1

/-! ## 로그 좌표의 등거리 사상 -/

theorem logFun_add_ae (f g : Hstar) :
    logFun (rep (f + g)) =ᵐ[volume] logFun (rep f) + logFun (rep g) := by
  have h : rep (f + g) =ᵐ[muStar] rep f + rep g := by
    filter_upwards [(coeFn_ae_eq_rep (f + g)).symm, Lp.coeFn_add f g, coeFn_ae_eq_rep f,
      coeFn_ae_eq_rep g] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.add_apply]
  filter_upwards [comp_exp_ae_eq h] with u hu
  simp only [logFun, Pi.add_apply] at hu ⊢
  rw [hu, mul_add]

theorem logFun_smul_ae (c : ℂ) (f : Hstar) :
    logFun (rep (c • f)) =ᵐ[volume] c • logFun (rep f) := by
  have h : rep (c • f) =ᵐ[muStar] c • rep f := by
    filter_upwards [(coeFn_ae_eq_rep (c • f)).symm, Lp.coeFn_smul c f, coeFn_ae_eq_rep f]
      with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply]
  filter_upwards [comp_exp_ae_eq h] with u hu
  simp only [logFun, Pi.smul_apply, smul_eq_mul] at hu ⊢
  rw [hu]
  ring

/-- **로그 좌표의 등거리 사상** `H_* → L²(ℝ)`, `f ↦ [u ↦ e^{-u/2} f(e^u)]`. -/
noncomputable def logIso : Hstar →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_logFun f).toLp (logFun (rep f))
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (logFun_add_ae f g)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (logFun_smul_ae c f)
  norm_map' f := by
    have h := norm_toLp_sq (memLp_logFun f)
    rw [integral_norm_logFun_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem logIso_ae_eq (f : Hstar) : (logIso f : ℝ → ℂ) =ᵐ[volume] logFun (rep f) :=
  (memLp_logFun f).coeFn_toLp

/-! ## 멜린–플랑슈렐 등거리 -/

/-- **멜린–플랑슈렐 등거리** `H_* → L²(ℝ)`: 로그 좌표 뒤에 `L²` 푸리에 변환을 붙인 것. -/
noncomputable def mellinPlancherel : Hstar →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.comp logIso

theorem norm_mellinPlancherel (f : Hstar) : ‖mellinPlancherel f‖ = ‖f‖ :=
  mellinPlancherel.norm_map f

theorem inner_mellinPlancherel (f g : Hstar) :
    inner ℂ (mellinPlancherel f) (mellinPlancherel g) = inner ℂ f g :=
  mellinPlancherel.inner_map_map f g

/-- **점마다의 멜린 꼴.** `𝓕 (logFun F) ξ = mellin F (-1/2 - 2π i ξ)`. -/
theorem fourier_logFun_eq_mellin (F : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (logFun F) ξ = mellin F (-(1 / 2 : ℂ) - 2 * π * ξ * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin, ← integral_comp_exp]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hcpow : ∀ z : ℂ, ((Real.exp u : ℝ) : ℂ) ^ z = Complex.exp ((u : ℂ) * z) := by
    intro z
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
      Real.log_exp]
  simp only [logFun, Complex.real_smul, smul_eq_mul]
  rw [hcpow, Complex.ofReal_exp, Complex.ofReal_exp, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Gear.PD.Ch2.RH.MellinPlancherel

/-! ## 쓰인 공리 -/

