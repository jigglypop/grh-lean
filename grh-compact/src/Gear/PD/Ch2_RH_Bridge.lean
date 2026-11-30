-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_ZetaStrip

/-!
# 제4편 제1장 정리 7(d), (f): 영점 장벽과 고전 진술 쪽으로 가는 방향

`Ch2_RH_Space` 의 대상 (`Hstar`, `gammaLp`, `hLp`, `W`, `dK`) 과 Mathlib 의 `riemannZeta` 에 대해 다음을 증명한다.

* `zero_barrier`, `zero_barrier_dK` (정리 7(d)): `ζ(ρ) = 0`, `1/2 < Re ρ < 1` 이면 모든 `K` 와
  모든 `u ∈ 𝒲_K` 에서 `(2 Re ρ - 1) / |ρ|² ≤ ‖h - u‖²`, 따라서 `(2 Re ρ - 1) / |ρ|² ≤ d_K²`.
* `strip_zeros_on_critical_line_of_tendsto_dK` (정리 7(f) 의 `⟸`): `Tendsto dK atTop (𝓝 0)` 이면 열린 임계띠의
  영점은 모두 `Re = 1/2` 위에 있다.
* `strip_zeros_on_critical_line_of_mem_closure`: 같은 결론을 `h ∈ closure (⋃_{K ≥ 1} 𝒲_K)` 에서 낸다.

증명은 원고의 것과 같다. 시험 함수 `g(r) = conj(r^{1-ρ}) 𝟙(r > 1) ∈ H_*` 에 대해
`⟪g, f⟫ = ∫_1^∞ f(r) r^{-ρ-1} dr` 이고, 임계띠의 분수부 적분 공식 (`Ch2_RH_ZetaStrip`) 으로
`⟪g, γ_d⟫ = (d^{-ρ} - d^{-1}) · (-ζ(ρ)/ρ) = 0`, `⟪g, h⟫ = 1/ρ`, `‖g‖² = 1/(2 Re ρ - 1)` 이므로
코시–슈바르츠 부등식이 하한을 준다. `Re ρ < 1/2` 인 영점은 함수방정식 (`riemannZeta_one_sub`) 으로
`1 - ρ` 로 옮긴다.
-/

section

namespace Gear.PD.Ch2.RH

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ComplexConjugate

/-! ## 가중치와 거듭제곱의 계산 -/

theorem inv_sq_mul_norm_cpow_sq {r : ℝ} (hr : 0 < r) (ρ : ℂ) :
    (r ^ 2)⁻¹ * ‖(r : ℂ) ^ (1 - ρ)‖ ^ 2 = r ^ (-(2 * ρ.re)) := by
  rw [norm_cpow_eq_rpow_re_of_pos hr]
  have h1 : (r ^ 2)⁻¹ = r ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]
  have h2 : (r ^ (1 - ρ).re) ^ 2 = r ^ ((1 - ρ).re * 2) := by
    rw [Real.rpow_mul hr.le, Real.rpow_two]
  rw [h1, h2, ← Real.rpow_add hr]
  congr 1
  simp only [sub_re, one_re]
  ring

theorem inv_sq_mul_cpow {r : ℝ} (hr : 0 < r) (ρ : ℂ) :
    (((r ^ 2)⁻¹ : ℝ) : ℂ) * (r : ℂ) ^ (1 - ρ) = (r : ℂ) ^ (-ρ - 1) := by
  have hne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have h : (r : ℂ) ^ (1 - ρ) = (r : ℂ) ^ (-ρ - 1) * (r : ℂ) ^ (2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hne]
    congr 1
    ring
  have h2 : (r : ℂ) ^ (2 : ℂ) = (r : ℂ) ^ 2 := by
    exact_mod_cast Complex.cpow_natCast (r : ℂ) 2
  rw [h, h2]
  push_cast
  field_simp

/-! ## 시험 함수 -/

/-- 영점 장벽의 시험 함수 `conj(r^{1-ρ}) 𝟙(r > 1)`. -/
noncomputable def probe (ρ : ℂ) : ℝ → ℂ :=
  indicator (Ioi (1 : ℝ)) fun r => conj ((r : ℂ) ^ (1 - ρ))

theorem measurable_probe (ρ : ℂ) : Measurable (probe ρ) :=
  (continuous_conj.measurable.comp
    (Complex.continuous_ofReal.measurable.pow_const _)).indicator measurableSet_Ioi

theorem memLp_probe {ρ : ℂ} (hρ : 1 / 2 < ρ.re) : MemLp (probe ρ) 2 muStar := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_probe ρ).aestronglyMeasurable, muStar,
    integrable_withDensity_iff_integrable_smul measurable_dens]
  have hpt : ∀ r : ℝ, dens r • ‖probe ρ r‖ ^ 2
      = indicator (Ioi (1 : ℝ)) (fun r : ℝ => r ^ (-(2 * ρ.re))) r := by
    intro r
    unfold probe
    by_cases hr : r ∈ Ioi (1 : ℝ)
    · have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one hr
      rw [indicator_of_mem hr, indicator_of_mem hr, NNReal.smul_def, smul_eq_mul, dens_coe_real,
        Complex.norm_conj, inv_sq_mul_norm_cpow_sq hr0]
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, norm_zero]
      simp
  simp_rw [hpt]
  rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioi_zero_inter_Ioi_one]
  exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

/-- 시험 함수의 `H_*` 원소. -/
noncomputable def probeLp {ρ : ℂ} (hρ : 1 / 2 < ρ.re) : Hstar := (memLp_probe hρ).toLp (probe ρ)

/-- `⟪g, f⟫ = ∫_1^∞ f(r) r^{-ρ-1} dr`. -/
theorem inner_probeLp_toLp {ρ : ℂ} (hρ : 1 / 2 < ρ.re) {f : ℝ → ℂ} (hf : MemLp f 2 muStar) :
    inner ℂ (probeLp hρ) (hf.toLp f) = ∫ r in Ioi (1 : ℝ), (r : ℂ) ^ (-ρ - 1) * f r := by
  rw [L2.inner_def]
  have hae : (fun a : ℝ => inner ℂ ((probeLp hρ : ℝ → ℂ) a) ((hf.toLp f : ℝ → ℂ) a))
      =ᵐ[muStar] fun a => indicator (Ioi (1 : ℝ)) (fun r : ℝ => (r : ℂ) ^ (1 - ρ) * f r) a := by
    filter_upwards [(memLp_probe hρ).coeFn_toLp, hf.coeFn_toLp] with a h1 h2
    have h1' : (probeLp hρ : ℝ → ℂ) a = probe ρ a := h1
    rw [h1', h2]
    unfold probe
    by_cases ha : a ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ha, indicator_of_mem ha, RCLike.inner_apply, conj_conj, mul_comm]
    · rw [indicator_of_notMem ha, indicator_of_notMem ha, inner_zero_left]
  rw [integral_congr_ae hae, muStar, integral_withDensity_eq_integral_smul measurable_dens]
  have hpt : ∀ a : ℝ, dens a • indicator (Ioi (1 : ℝ)) (fun r : ℝ => (r : ℂ) ^ (1 - ρ) * f r) a
      = indicator (Ioi (1 : ℝ)) (fun r : ℝ => (r : ℂ) ^ (-ρ - 1) * f r) a := by
    intro a
    by_cases ha : a ∈ Ioi (1 : ℝ)
    · have ha0 : (0 : ℝ) < a := lt_trans zero_lt_one ha
      rw [indicator_of_mem ha, indicator_of_mem ha, dens_smul, ← mul_assoc, inv_sq_mul_cpow ha0]
    · rw [indicator_of_notMem ha, indicator_of_notMem ha, smul_zero]
  simp_rw [hpt]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_zero_inter_Ioi_one]

/-- `‖g‖² = 1 / (2 Re ρ - 1)`. -/
theorem norm_probeLp_sq {ρ : ℂ} (hρ : 1 / 2 < ρ.re) : ‖probeLp hρ‖ ^ 2 = (2 * ρ.re - 1)⁻¹ := by
  have h1 : inner ℂ (probeLp hρ) (probeLp hρ) = ((‖probeLp hρ‖ : ℝ) : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  have h2 : inner ℂ (probeLp hρ) (probeLp hρ)
      = ∫ r in Ioi (1 : ℝ), (r : ℂ) ^ (-ρ - 1) * probe ρ r :=
    inner_probeLp_toLp hρ (memLp_probe hρ)
  have h3 : ∫ r in Ioi (1 : ℝ), (r : ℂ) ^ (-ρ - 1) * probe ρ r
      = ∫ r in Ioi (1 : ℝ), ((r ^ (-(2 * ρ.re)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one hr
    simp only [probe, indicator_of_mem hr]
    rw [← inv_sq_mul_cpow hr0, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← ofReal_mul, inv_sq_mul_norm_cpow_sq hr0]
  rw [h2, h3, integral_complex_ofReal, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one] at h1
  have h5 : -1 ^ (-(2 * ρ.re) + 1) / (-(2 * ρ.re) + 1) = ‖probeLp hρ‖ ^ 2 := by
    exact_mod_cast h1
  have h6 : -(2 * ρ.re) + 1 = -(2 * ρ.re - 1) := by ring
  rw [← h5, Real.one_rpow, h6, neg_div_neg_eq, one_div]

/-! ## 시험 함수와 `h`, `γ_d` 의 내적 -/

theorem inner_probeLp_hLp {ρ : ℂ} (hρ : 1 / 2 < ρ.re) : inner ℂ (probeLp hρ) hLp = 1 / ρ := by
  unfold hLp
  rw [inner_probeLp_toLp hρ memLp_h]
  have hcongr : ∫ r in Ioi (1 : ℝ), (r : ℂ) ^ (-ρ - 1) * (hFn r : ℂ)
      = ∫ r in Ioi (1 : ℝ), (r : ℂ) ^ (-ρ - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : (1 : ℝ) < r := hr
    have h1 : hFn r = 1 := by
      unfold hFn
      rw [ite_eq_left hr']
    simp only [h1, ofReal_one, mul_one]
  have hre : (-ρ - 1).re < -1 := by
    have h : (-ρ - 1).re = -ρ.re - 1 := by simp
    rw [h]
    linarith
  rw [hcongr, integral_Ioi_cpow_of_lt hre zero_lt_one]
  have h2 : -ρ - 1 + 1 = -ρ := by ring
  rw [h2, ofReal_one, one_cpow, neg_div_neg_eq]

theorem mellin_tauC_eq_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    mellin tauC (-ρ) = 0 := by
  have h := riemannZeta_eq_neg_mul_mellin_tauC h0 h1
  rw [hζ] at h
  have hρ0 : ρ ≠ 0 := by
    intro h'
    rw [h'] at h0
    simp at h0
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact absurd (neg_eq_zero.mp h') hρ0
  · exact h'

theorem gammaFn_coe (d : ℕ) (t : ℝ) :
    ((gammaFn d t : ℝ) : ℂ) = tauC ((d : ℝ)⁻¹ * t) - (d : ℂ)⁻¹ • tauC t := by
  unfold gammaFn tauC
  rw [smul_eq_mul, div_eq_inv_mul t (d : ℝ)]
  push_cast
  ring

/-- 영점에서 `γ_d` 의 멜린 적분은 `0` 이다: `(d^{-ρ} - d^{-1}) · (-ζ(ρ)/ρ) = 0`. -/
theorem mellin_gamma_eq_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    {d : ℕ} (hd : 0 < d) : mellin (fun t : ℝ => ((gammaFn d t : ℝ) : ℂ)) (-ρ) = 0 := by
  have hdpos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hd)
  have hconv : MellinConvergent tauC (-ρ) := (hasMellin_tauC h0 h1).1
  have hconv1 : MellinConvergent (fun t : ℝ => tauC ((d : ℝ)⁻¹ * t)) (-ρ) :=
    (MellinConvergent.comp_mul_left hdpos).mpr hconv
  have hconv2 : MellinConvergent (fun t : ℝ => (d : ℂ)⁻¹ • tauC t) (-ρ) := hconv.const_smul _
  have hfun : (fun t : ℝ => ((gammaFn d t : ℝ) : ℂ))
      = fun t : ℝ => tauC ((d : ℝ)⁻¹ * t) - (d : ℂ)⁻¹ • tauC t := funext (gammaFn_coe d)
  rw [hfun, (hasMellin_sub hconv1 hconv2).2, mellin_comp_mul_left _ _ hdpos, mellin_const_smul,
    mellin_tauC_eq_zero hζ h0 h1]
  simp

/-- `γ_d` 는 첫 칸에서 `0` 이므로 `(1, ∞)` 위의 적분은 멜린 적분과 같다. -/
theorem setIntegral_Ioi_one_gamma (ρ : ℂ) {d : ℕ} (hd : 0 < d) :
    ∫ r in Ioi (1 : ℝ), (r : ℂ) ^ (-ρ - 1) * ((gammaFn d r : ℝ) : ℂ)
      = mellin (fun t : ℝ => ((gammaFn d t : ℝ) : ℂ)) (-ρ) := by
  rw [mellin]
  have hae : (fun t : ℝ => (t : ℂ) ^ (-ρ - 1) • ((gammaFn d t : ℝ) : ℂ))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => indicator (Ioi (1 : ℝ))
        (fun r : ℝ => (r : ℂ) ^ (-ρ - 1) * ((gammaFn d r : ℝ) : ℂ)) t := by
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({1} : Set ℝ) :=
      (countable_singleton (1 : ℝ)).ae_notMem _
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioi] with t ht1 ht0
    have ht1' : t ≠ 1 := ht1
    have ht0' : (0 : ℝ) < t := ht0
    rcases lt_or_gt_of_ne ht1' with h | h
    · have hnot : t ∉ Ioi (1 : ℝ) := not_lt.mpr h.le
      rw [indicator_of_notMem hnot, gammaFn_eq_zero hd ht0' h]
      simp
    · have hmem : t ∈ Ioi (1 : ℝ) := h
      rw [indicator_of_mem hmem, smul_eq_mul]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi, Ioi_zero_inter_Ioi_one]

theorem inner_probeLp_gammaLp {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (d : ℕ) : inner ℂ (probeLp hρ) (gammaLp d) = 0 := by
  unfold gammaLp
  split_ifs with hd
  · rw [inner_probeLp_toLp hρ (memLp_gamma hd), setIntegral_Ioi_one_gamma ρ hd,
      mellin_gamma_eq_zero hζ (by linarith) h1 hd]
  · exact inner_zero_right _

theorem inner_probeLp_of_mem_W {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) {K : ℕ} {u : Hstar} (hu : u ∈ W K) : inner ℂ (probeLp hρ) u = 0 := by
  unfold W at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, _, rfl⟩ := hx
    exact inner_probeLp_gammaLp hζ hρ h1 d
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-! ## 정리 7(d): 영점 장벽 -/

/-- **정리 7(d).** `ζ(ρ) = 0`, `1/2 < Re ρ < 1` 이면 모든 `u ∈ 𝒲_K` 에서
`(2 Re ρ - 1) / |ρ|² ≤ ‖h - u‖²`. -/
theorem zero_barrier {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    {K : ℕ} {u : Hstar} (hu : u ∈ W K) : (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤ ‖hLp - u‖ ^ 2 := by
  have hρ0 : ρ ≠ 0 := by
    intro h'
    rw [h'] at hρ
    norm_num at hρ
  have hin : inner ℂ (probeLp hρ) (hLp - u) = 1 / ρ := by
    rw [inner_sub_right, inner_probeLp_hLp hρ, inner_probeLp_of_mem_W hζ hρ h1 hu, sub_zero]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (probeLp hρ) (hLp - u)
  rw [hin, norm_div, norm_one] at hcs
  have hpos : 0 < 2 * ρ.re - 1 := by linarith
  have hnρ : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hne1 : ‖ρ‖ ≠ 0 := hnρ.ne'
  have hne2 : 2 * ρ.re - 1 ≠ 0 := hpos.ne'
  have hsq : (1 / ‖ρ‖) ^ 2 ≤ (‖probeLp hρ‖ * ‖hLp - u‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcs 2
  rw [mul_pow, norm_probeLp_sq hρ] at hsq
  calc (2 * ρ.re - 1) / ‖ρ‖ ^ 2 = (2 * ρ.re - 1) * (1 / ‖ρ‖) ^ 2 := by
        field_simp
    _ ≤ (2 * ρ.re - 1) * ((2 * ρ.re - 1)⁻¹ * ‖hLp - u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hpos.le
    _ = ‖hLp - u‖ ^ 2 := by
        field_simp

/-- **정리 7(d).** 같은 가정에서 `(2 Re ρ - 1) / |ρ|² ≤ d_K²`. -/
theorem zero_barrier_dK {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (K : ℕ) : (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤ dK K ^ 2 := by
  have hc : 0 ≤ (2 * ρ.re - 1) / ‖ρ‖ ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have hle : Real.sqrt ((2 * ρ.re - 1) / ‖ρ‖ ^ 2) ≤ dK K := by
    unfold dK
    refine le_ciInf fun u => ?_
    have h := Real.sqrt_le_sqrt (zero_barrier hζ hρ h1 u.2)
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  calc (2 * ρ.re - 1) / ‖ρ‖ ^ 2 = Real.sqrt ((2 * ρ.re - 1) / ‖ρ‖ ^ 2) ^ 2 :=
        (Real.sq_sqrt hc).symm
    _ ≤ dK K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

/-! ## 정리 7(f) 의 `⟸` -/

/-- **정리 7(f) 의 `⟸`.** `Tendsto dK atTop (𝓝 0)` 이면 `ζ` 의 열린 임계띠 영점은 모두 `Re = 1/2` 위에 있다. -/
theorem strip_zeros_on_critical_line_of_tendsto_dK (h : Tendsto dK atTop (𝓝 0)) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  have key : ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 < ρ.re → ρ.re < 1 → False := by
    intro ρ hζ hρ h1
    have hρ0 : ρ ≠ 0 := by
      intro h'
      rw [h'] at hρ
      norm_num at hρ
    have hlim : Tendsto (fun K => dK K ^ 2) atTop (𝓝 0) := by
      simpa using h.pow 2
    have hle : (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤ 0 :=
      ge_of_tendsto' hlim fun K => zero_barrier_dK hζ hρ h1 K
    have hpos : 0 < (2 * ρ.re - 1) / ‖ρ‖ ^ 2 :=
      div_pos (by linarith) (pow_pos (norm_pos_iff.mpr hρ0) 2)
    exact absurd hle (not_le.mpr hpos)
  intro ρ hζ h0 h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hζ' : riemannZeta (1 - ρ) = 0 := by
      have hn : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
        intro n hn
        have hre : ρ.re = -(n : ℝ) := by
          rw [hn]
          simp
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hone : ρ ≠ 1 := by
        intro hn
        have hre : ρ.re = 1 := by
          rw [hn]
          simp
        linarith
      rw [riemannZeta_one_sub hn hone, hζ, mul_zero]
    have hre : (1 - ρ).re = 1 - ρ.re := by simp
    exact key (1 - ρ) hζ' (by rw [hre]; linarith) (by rw [hre]; linarith)
  · exact key ρ hζ hgt h1

/-- 같은 결론을 `h ∈ closure (⋃_{K ≥ 1} 𝒲_K)` 에서 낸다. -/
theorem strip_zeros_on_critical_line_of_mem_closure
    (h : hLp ∈ closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar))) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 :=
  strip_zeros_on_critical_line_of_tendsto_dK (tendsto_dK_zero_iff.mpr h)

end Gear.PD.Ch2.RH

/-! ## 쓰인 공리 -/

