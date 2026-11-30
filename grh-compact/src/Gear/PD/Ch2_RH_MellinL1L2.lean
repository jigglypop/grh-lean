-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_MellinPlancherel
import Gear.PD.Ch2_RH_Bridge
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# 제2장: `L¹ ∩ L²` 위의 푸리에 일치와 `h`, `γ_d` 의 멜린–플랑슈렐 상

이름공간은 `Gear.PD.Ch2.RH.MellinPlancherel` 이다. `s(ξ) = 1/2 + 2π i ξ` (`critLine ξ`).

* `fourier_toLp_ae_eq`: `g ∈ L¹(ℝ) ∩ L²(ℝ)` 이면 `L²` 푸리에 변환 `𝓕 [g]` 와 적분 푸리에 변환 `𝓕 g` 가 거의
  어디서나 같다. 증명은 매끈하고 받침이 콤팩트한 시험 함수 `φ` 와의 짝 `∫ φ • F` 를 쓴다: 템퍼드 분포의 푸리에
  변환 (`Lp.fourier_toTemperedDistribution_eq`) 과 곱셈 공식 (`integral_fourierIntegral_smul_eq_flip`) 으로 두 짝이
  같고, `ae_eq_of_integral_contDiff_smul_eq` 로 두 함수가 거의 어디서나 같다.
* `mellinPlancherel_toLp_ae_eq`: `F ∈ H_*` 이고 `logFun F` 가 적분가능하면 거의 모든 `ξ` 에서
  `mellinPlancherel [F] (ξ) = mellin F (-s(ξ))`.
* `integrable_logFun_of_bound`: `‖F‖ ≤ 1` 이고 `(0, 1)` 에서 `F = 0` 이면 `logFun F` 는 적분가능하다.
* `mellin_hFn`, `mellinPlancherel_hLp`: `M(h)(ξ) = 1 / s(ξ)`.
* `mellin_gammaFn`, `mellinPlancherel_gammaLp`: `d ≥ 1` 에서 `M(γ_d)(ξ) = (d^{-s(ξ)} - d^{-1}) · (-ζ(s(ξ)) / s(ξ))`.
-/

section

namespace Gear.PD.Ch2.RH.MellinPlancherel

open Gear.PD.Ch2.RH MeasureTheory Set Filter Real FourierTransform SchwartzMap
open scoped ENNReal

/-! ## `L¹ ∩ L²` 위의 푸리에 변환 -/

/-- **`L¹ ∩ L²` 위의 일치.** `g` 가 적분가능하고 `L²` 에 속하면 `L²` 푸리에 변환 `𝓕 [g]` 는 적분 푸리에 변환
`𝓕 g` 와 거의 어디서나 같다. -/
theorem fourier_toLp_ae_eq {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ((𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 g := by
  have hcont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hg2.toLp g))).locallyIntegrable one_le_two) hcont.locallyIntegrable ?_
  intro φ hφ hφc
  have hψ1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓢(ℝ, ℂ), ∀ x, ψ x = (φ x : ℂ) :=
    ⟨hψ1.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ), fun x => rfl⟩
  have hsmul : ∀ (x : ℝ) (z : ℂ), φ x • z = ψ x • z := fun x z => by
    rw [hψ, Complex.real_smul, smul_eq_mul]
  calc ∫ x, φ x • ((𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
      = ((𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ψ := by
        rw [Lp.toTemperedDistribution_apply]
        simp_rw [hsmul]
    _ = (𝓕 ((hg2.toLp g : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))) ψ := by
        rw [Lp.fourier_toTemperedDistribution_eq]
    _ = ((hg2.toLp g : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) (𝓕 ψ) := rfl
    _ = ∫ x, 𝓕 ψ x • g x := by
        rw [Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hg2.coeFn_toLp] with x hx
        rw [hx]
    _ = ∫ ξ, ψ ξ • 𝓕 g ξ := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
          Real.continuous_fourierChar continuous_inner ψ.integrable hg1
    _ = ∫ ξ, φ ξ • 𝓕 g ξ := by
        simp_rw [hsmul]

/-! ## 임계선의 매개 -/

/-- 임계선의 매개 `s(ξ) = 1/2 + 2π i ξ`. -/
noncomputable def critLine (ξ : ℝ) : ℂ := 1 / 2 + 2 * π * ξ * Complex.I

theorem critLine_re (ξ : ℝ) : (critLine ξ).re = 1 / 2 := by
  simp [critLine]

theorem neg_half_sub_eq_neg_critLine (ξ : ℝ) :
    -(1 / 2 : ℂ) - 2 * π * ξ * Complex.I = -critLine ξ := by
  rw [critLine]
  ring

/-! ## 멜린–플랑슈렐 상의 멜린 꼴 -/

/-- `F ∈ H_*` 이고 `logFun F` 가 적분가능하면 거의 모든 `ξ` 에서 `mellinPlancherel [F] (ξ) = mellin F (-s(ξ))`. -/
theorem mellinPlancherel_toLp_ae_eq {F : ℝ → ℂ} (hF : MemLp F 2 muStar)
    (hint : Integrable (logFun F)) :
    (mellinPlancherel (hF.toLp F) : ℝ → ℂ) =ᵐ[volume] fun ξ => mellin F (-critLine ξ) := by
  have hrep : rep (hF.toLp F) =ᵐ[muStar] F := (coeFn_ae_eq_rep _).symm.trans hF.coeFn_toLp
  have hlog : logFun (rep (hF.toLp F)) =ᵐ[volume] logFun F := by
    filter_upwards [comp_exp_ae_eq hrep] with u hu
    have hu' : rep (hF.toLp F) (Real.exp u) = F (Real.exp u) := hu
    simp only [logFun, hu']
  have hF2 : MemLp (logFun F) 2 (volume : Measure ℝ) := MemLp.ae_eq hlog (memLp_logFun (hF.toLp F))
  have hiso : logIso (hF.toLp F) = hF2.toLp (logFun F) :=
    MemLp.toLp_congr (memLp_logFun (hF.toLp F)) hF2 hlog
  have hmp : mellinPlancherel (hF.toLp F) = 𝓕 (hF2.toLp (logFun F)) := by
    rw [← hiso]
    rfl
  rw [hmp]
  filter_upwards [fourier_toLp_ae_eq hint hF2] with ξ hξ
  rw [hξ, fourier_logFun_eq_mellin, neg_half_sub_eq_neg_critLine]

/-! ## 적분가능성 -/

/-- `‖F‖ ≤ 1` 이고 `(0, 1)` 에서 `F = 0` 이면 `logFun F` 는 적분가능하다: `‖logFun F u‖ ≤ 𝟙(u ≥ 0) e^{-u/2}`. -/
theorem integrable_logFun_of_bound {F : ℝ → ℂ} (hF : Measurable F) (hle : ∀ r, ‖F r‖ ≤ 1)
    (hzero : ∀ r, 0 < r → r < 1 → F r = 0) : Integrable (logFun F) := by
  have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2) * u)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by norm_num)
  have hIci : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2) * u)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
  have hb : Integrable (indicator (Ici (0 : ℝ)) fun u => Real.exp (-(1 / 2) * u)) :=
    hIci.integrable_indicator measurableSet_Ici
  have hmeas : Measurable (logFun F) := by
    unfold logFun
    fun_prop
  refine hb.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  by_cases hu : (0 : ℝ) ≤ u
  · rw [indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu)]
    have h1 : ‖logFun F u‖ = Real.exp (-u / 2) * ‖F (Real.exp u)‖ := by
      rw [logFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h1]
    calc Real.exp (-u / 2) * ‖F (Real.exp u)‖ ≤ Real.exp (-u / 2) * 1 :=
          mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2) * u) := by
          rw [mul_one]
          congr 1
          ring
  · rw [indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu)]
    have hlt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr (not_le.mp hu)
    rw [logFun, hzero _ (Real.exp_pos u) hlt, mul_zero, norm_zero]

theorem integrable_logFun_hFn : Integrable (logFun fun r => (hFn r : ℂ)) :=
  integrable_logFun_of_bound (Complex.measurable_ofReal.comp measurable_hFn)
    (fun r => by
      unfold hFn
      split_ifs <;> simp)
    (fun r _ h1 => by simp [hFn, not_lt.mpr h1.le])

theorem integrable_logFun_gammaFn {d : ℕ} (hd : 0 < d) :
    Integrable (logFun fun r => ((gammaFn d r : ℝ) : ℂ)) :=
  integrable_logFun_of_bound (Complex.measurable_ofReal.comp (measurable_gammaFn d))
    (fun r => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_gammaFn_le hd r)
    (fun r h0 h1 => by rw [gammaFn_eq_zero hd h0 h1, Complex.ofReal_zero])

/-! ## `h` 의 멜린 상: `M(h) = 1 / s` -/

/-- `Re s > 0` 에서 `mellin h (-s) = ∫_1^∞ t^{-s-1} dt = 1 / s`. -/
theorem mellin_hFn {s : ℂ} (hs : 0 < s.re) : mellin (fun t : ℝ => (hFn t : ℂ)) (-s) = 1 / s := by
  rw [mellin]
  have hfun : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • (hFn t : ℂ))
      = indicator (Ioi (1 : ℝ)) fun t : ℝ => (t : ℂ) ^ (-s - 1) := by
    funext t
    by_cases ht : 1 < t
    · rw [indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht)]
      simp [hFn, ht]
    · rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht)]
      simp [hFn, ht]
  have hre : (-s - 1).re < -1 := by
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  rw [hfun, setIntegral_indicator measurableSet_Ioi, Ioi_zero_inter_Ioi_one,
    integral_Ioi_cpow_of_lt hre zero_lt_one]
  have h2 : -s - 1 + 1 = -s := by ring
  rw [h2, Complex.ofReal_one, Complex.one_cpow, neg_div_neg_eq]

/-- **`M(h) = 1 / s`.** 거의 모든 `ξ` 에서 `mellinPlancherel h (ξ) = 1 / s(ξ)`. -/
theorem mellinPlancherel_hLp :
    (mellinPlancherel hLp : ℝ → ℂ) =ᵐ[volume] fun ξ => 1 / critLine ξ := by
  unfold hLp
  filter_upwards [mellinPlancherel_toLp_ae_eq memLp_h integrable_logFun_hFn] with ξ hξ
  rw [hξ, mellin_hFn (by rw [critLine_re]; norm_num)]

/-! ## `γ_d` 의 멜린 상: `M(γ_d) = (d^{-s} - d^{-1}) · (-ζ(s) / s)` -/

/-- `0 < Re s < 1`, `d ≥ 1` 에서 `mellin γ_d (-s) = (d^{-s} - d^{-1}) · (-ζ(s) / s)`. -/
theorem mellin_gammaFn {d : ℕ} (hd : 0 < d) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin (fun t : ℝ => ((gammaFn d t : ℝ) : ℂ)) (-s)
      = ((d : ℂ) ^ (-s) - (d : ℂ)⁻¹) * (-riemannZeta s / s) := by
  have hdpos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hd)
  have hconv : MellinConvergent tauC (-s) := (hasMellin_tauC h0 h1).1
  have hconv1 : MellinConvergent (fun t : ℝ => tauC ((d : ℝ)⁻¹ * t)) (-s) :=
    (MellinConvergent.comp_mul_left hdpos).mpr hconv
  have hconv2 : MellinConvergent (fun t : ℝ => (d : ℂ)⁻¹ • tauC t) (-s) := hconv.const_smul _
  have hfun : (fun t : ℝ => ((gammaFn d t : ℝ) : ℂ))
      = fun t : ℝ => tauC ((d : ℝ)⁻¹ * t) - (d : ℂ)⁻¹ • tauC t := funext (gammaFn_coe d)
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h0
    exact lt_irrefl _ h0
  have hM : mellin tauC (-s) = -riemannZeta s / s := by
    rw [riemannZeta_eq_neg_mul_mellin_tauC h0 h1, neg_mul, neg_neg, mul_div_cancel_left₀ _ hs0]
  have hpow : (((d : ℝ)⁻¹ : ℝ) : ℂ) ^ (-(-s)) = (d : ℂ) ^ (-s) := by
    rw [neg_neg, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne), ← Complex.cpow_neg]
  rw [hfun, (hasMellin_sub hconv1 hconv2).2, mellin_comp_mul_left _ _ hdpos, mellin_const_smul,
    hpow, hM, smul_eq_mul, smul_eq_mul]
  ring

/-- **`M(γ_d)`.** `d ≥ 1` 에서 거의 모든 `ξ` 에서
`mellinPlancherel γ_d (ξ) = (d^{-s(ξ)} - d^{-1}) · (-ζ(s(ξ)) / s(ξ))`. -/
theorem mellinPlancherel_gammaLp {d : ℕ} (hd : 0 < d) :
    (mellinPlancherel (gammaLp d) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
      ((d : ℂ) ^ (-critLine ξ) - (d : ℂ)⁻¹) * (-riemannZeta (critLine ξ) / critLine ξ) := by
  have hγ : gammaLp d = (memLp_gamma hd).toLp _ := by
    simp only [gammaLp, hd, ↓reduceDIte]
  rw [hγ]
  filter_upwards [mellinPlancherel_toLp_ae_eq (memLp_gamma hd) (integrable_logFun_gammaFn hd)]
    with ξ hξ
  rw [hξ, mellin_gammaFn hd (by rw [critLine_re]; norm_num) (by rw [critLine_re]; norm_num)]

end Gear.PD.Ch2.RH.MellinPlancherel

/-! ## 쓰인 공리 -/

