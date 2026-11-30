-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_XiRatio
import Gear.PD.Ch2_RH_ShiftedMobius
import Gear.PD.Ch2_RH_ReducedCohomology
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# 제2장: 리만 가설에서 임계선 위의 `ζ` 근사로

이름공간은 `Gear.PD.Ch2.RH.CriticalApprox` 이다. `s = critLine ξ = 1/2 + 2πiξ`,
무게 `w_r(ξ) = (1 + |Im s|)^r / ‖s‖²` (`critWeight`, `r < 1` 에서 적분 가능) 로 둔다.

* `zeta_half_line_bound`: 리만 가설 아래 `Re s = 1/2` 에서 `‖ζ(s)‖ ≤ C_Z (1 + |Im s|)^{1/8}`.
* `countable_zeta_zeros_critLine`: 임계선 위 `ζ` 의 영점 매개 집합은 셀 수 있다 (고립 영점, 항등 정리).
* `tendsto_integral_termA`: 리만 가설 아래 `ε → 0⁺` 에서 `∫ ‖s⁻¹ (1 - ζ(s)/ζ(s+ε))‖² dξ → 0`
  (`Ch2_RH_XiRatio.zeta_shift_ratio_of_rh` 의 `ε` 에 무관한 지배 함수 `(1+C)² w_{1/4}` 와 르베그 지배 정리).
* `tendsto_inv_zeta_one_add`: `ε → 0⁺` 에서 `ζ(1+ε)⁻¹ → 0`.
* `sum_approxCoeff`: 계수 `c_d = -μ(d) d^{-ε} e^{-d/X}` (`d < N`, 제곱인수 없음) 에서
  `∑_{d ∈ S} c_d (d^{-s} - d^{-1}) = -P_{X,N}(s+ε) + P_{X,N}(1+ε)`.
* `norm_residualMellin_sq_le`: `‖잔차(ξ)‖² ≤ 2 ‖s⁻¹(1 - ζ(s)/ζ(s+ε))‖² + 2 C_Z² (5θ)² w_{1/2}(ξ)`
  (`Ch2_RH_ShiftedMobius` 의 등고선 이동 상계와 꼬리 상계).
* `criticalLineZetaApprox_of_rh`: `RiemannHypothesis → CriticalLineZetaApprox`.
* `baezDuarteNecessity_holds`: `BaezDuarteNecessity`.
* `riemannHypothesis_iff_criticalLineZetaApprox`, `riemannHypothesis_bridge` (정리 7(f) 의 세 조건),
  `riemannHypothesis_iff_tendsto_dK`, `riemannHypothesis_iff_cls_eq_zero`.
-/

section

namespace Gear.PD.Ch2.RH.CriticalApprox

open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.MellinPlancherel
open Gear.PD.Ch2.RH.BaezDuarte
open Gear.PD.Ch2.RH.ZetaGrowth Gear.PD.Ch2.RH.MobiusSum
open Gear.PD.Ch2.RH.GammaVertical Gear.PD.Ch2.RH.XiRatio
open Gear.PD.Ch2.RH.ShiftedMobius
open Complex Filter Topology MeasureTheory Set

/-! ## 1. 임계선의 무게 -/

theorem continuous_critLine : Continuous critLine := by
  unfold critLine
  fun_prop

theorem critLine_im (ξ : ℝ) : (critLine ξ).im = 2 * Real.pi * ξ := by
  simp [critLine]

theorem critLine_ne_one (ξ : ℝ) : critLine ξ ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [critLine_re, Complex.one_re] at this
  norm_num at this

theorem one_add_abs_im_sq_le {s : ℂ} (hs : s.re = 1 / 2) : (1 + |s.im|) ^ 2 ≤ 8 * ‖s‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hs]
  nlinarith [sq_abs s.im, abs_nonneg s.im, sq_nonneg (|s.im| - 1 / 7)]

/-- 임계선 위의 무게 `(1 + |Im s|)^r / ‖s‖²`, `s = critLine ξ`. -/
noncomputable def critWeight (r : ℝ) (ξ : ℝ) : ℝ :=
  (1 + |(critLine ξ).im|) ^ r / ‖critLine ξ‖ ^ 2

theorem critWeight_nonneg (r ξ : ℝ) : 0 ≤ critWeight r ξ := by
  unfold critWeight
  positivity

theorem continuous_critWeight (r : ℝ) : Continuous (critWeight r) := by
  unfold critWeight
  refine Continuous.div ?_ ?_ ?_
  · exact (continuous_const.add (continuous_abs.comp
      (Complex.continuous_im.comp continuous_critLine))).rpow_const
      (fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne')
  · exact (continuous_norm.comp continuous_critLine).pow 2
  · intro ξ
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (critLine_ne_zero ξ))

theorem critWeight_le (r : ℝ) (hr : r < 1) (ξ : ℝ) :
    critWeight r ξ ≤ 8 * (1 + ‖ξ‖) ^ (-(2 - r)) := by
  unfold critWeight
  set t := (critLine ξ).im with ht
  have h1 := one_add_abs_im_sq_le (critLine_re ξ)
  rw [← ht] at h1
  have ht1 : 0 < 1 + |t| := by positivity
  have hs : 0 < ‖critLine ξ‖ ^ 2 := by
    have := norm_pos_iff.mpr (critLine_ne_zero ξ)
    positivity
  have htξ : 1 + ‖ξ‖ ≤ 1 + |t| := by
    rw [ht, critLine_im, Real.norm_eq_abs, abs_mul, abs_mul, abs_two,
      abs_of_pos Real.pi_pos]
    have : |ξ| ≤ 2 * Real.pi * |ξ| := by
      have := Real.two_le_pi
      nlinarith [abs_nonneg ξ]
    linarith
  have hξ1 : 0 < 1 + ‖ξ‖ := by positivity
  have hpow : (1 + |t|) ^ (-(2 - r)) ≤ (1 + ‖ξ‖) ^ (-(2 - r)) :=
    Real.rpow_le_rpow_of_nonpos hξ1 htξ (by linarith)
  have hsplit : (1 + |t|) ^ r = (1 + |t|) ^ (-(2 - r)) * (1 + |t|) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht1]
    norm_num
  rw [div_le_iff₀ hs, hsplit]
  calc (1 + |t|) ^ (-(2 - r)) * (1 + |t|) ^ 2
      ≤ (1 + ‖ξ‖) ^ (-(2 - r)) * (8 * ‖critLine ξ‖ ^ 2) := by gcongr
    _ = 8 * (1 + ‖ξ‖) ^ (-(2 - r)) * ‖critLine ξ‖ ^ 2 := by ring

theorem integrable_critWeight {r : ℝ} (hr : r < 1) : Integrable (critWeight r) := by
  have hint : Integrable (fun ξ : ℝ => 8 * (1 + ‖ξ‖) ^ (-(2 - r))) :=
    (integrable_one_add_norm (E := ℝ) (r := 2 - r) (by simp; linarith)).const_mul 8
  refine hint.mono' (continuous_critWeight r).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (critWeight_nonneg r ξ)]
  exact critWeight_le r hr ξ

/-! ## 2. 임계선 위의 `ζ` -/

theorem zeta_half_line_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ s : ℂ, s.re = 1 / 2 → ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (1 / 8 : ℝ) := by
  obtain ⟨C₁, hC₁, hC₁b⟩ := zeta_growth_of_rh hRH (1 / 8) (by norm_num)
  have hcont : Continuous (fun y : ℝ => riemannZeta ((1 / 2 : ℂ) + y * I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hne : (1 / 2 : ℂ) + y * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    exact ContinuousAt.comp (g := riemannZeta) (f := fun y : ℝ => (1 / 2 : ℂ) + y * I)
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨C₁ + |B| + 1, by positivity, fun s hs => ?_⟩
  have hp : 1 ≤ (1 + |s.im|) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  rcases le_or_gt |s.im| 2 with h | h
  · have hs' : s = (1 / 2 : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp [hs]
    have hb := hB s.im (abs_le.mp h)
    rw [← hs'] at hb
    calc ‖riemannZeta s‖ ≤ B := hb
      _ ≤ (C₁ + |B| + 1) * 1 := by linarith [le_abs_self B]
      _ ≤ (C₁ + |B| + 1) * (1 + |s.im|) ^ (1 / 8 : ℝ) := by gcongr
  · have hb := hC₁b s (by rw [hs]) (by rw [hs]; norm_num) h.le
    calc ‖riemannZeta s‖ ≤ C₁ * |s.im| ^ (1 / 8 : ℝ) := hb
      _ ≤ C₁ * (1 + |s.im|) ^ (1 / 8 : ℝ) := by
          gcongr
          linarith
      _ ≤ (C₁ + |B| + 1) * (1 + |s.im|) ^ (1 / 8 : ℝ) := by
          gcongr
          linarith [abs_nonneg B]

theorem continuous_zeta_critLine_add {ε : ℝ} (hε : ε ≠ 1 / 2) :
    Continuous (fun ξ : ℝ => riemannZeta (critLine ξ + ε)) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  have hne : critLine ξ + ε ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [critLine_re] at this
    apply hε
    linarith
  exact ContinuousAt.comp (g := riemannZeta) (f := fun ξ : ℝ => critLine ξ + ε)
    (differentiableAt_riemannZeta hne).continuousAt
    ((continuous_critLine.add continuous_const).continuousAt)

theorem continuous_zeta_critLine : Continuous (fun ξ : ℝ => riemannZeta (critLine ξ)) := by
  have h := continuous_zeta_critLine_add (ε := 0) (by norm_num)
  simpa using h

/-- `ζ` 의 영점은 `1` 이 아닌 각 점의 뚫린 근방에서 고립된다. -/
theorem riemannZeta_eventually_ne_zero {s₀ : ℂ} (hs₀ : s₀ ≠ 1) :
    ∀ᶠ s in 𝓝[≠] s₀, riemannZeta s ≠ 0 := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) hU
  rcases (han s₀ hs₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hEq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hs₀ h
    have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
    have h2' := hEq h2
    simp only [Pi.zero_apply] at h2'
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < (2 : ℂ).re) h2'
  · exact h

/-- 임계선 위 `ζ` 의 영점 매개 집합은 셀 수 있다. -/
theorem countable_zeta_zeros_critLine : {ξ : ℝ | riemannZeta (critLine ξ) = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro ξ₀ _
  rw [Filter.inf_principal_eq_bot]
  have hev := riemannZeta_eventually_ne_zero (critLine_ne_one ξ₀)
  have htend : Tendsto critLine (𝓝[≠] ξ₀) (𝓝[≠] (critLine ξ₀)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_critLine.tendsto ξ₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      intro h
      apply hξ
      have him := congrArg Complex.im h
      rw [critLine_im, critLine_im] at him
      have hπ : (2 * Real.pi) ≠ 0 := by positivity
      exact mul_left_cancel₀ hπ him
  filter_upwards [htend.eventually hev] with ξ hξ
  exact hξ

theorem ae_zeta_critLine_ne_zero : ∀ᵐ ξ : ℝ, riemannZeta (critLine ξ) ≠ 0 := by
  rw [ae_iff]
  simpa using countable_zeta_zeros_critLine.measure_zero volume

/-! ## 3. 이동 비 `ζ(s)/ζ(s+ε)` 와 르베그 지배 정리 -/

/-- `A_ε(ξ) = s⁻¹ (1 - ζ(s)/ζ(s+ε))`, `s = critLine ξ`. -/
noncomputable def termA (ε ξ : ℝ) : ℂ :=
  1 / critLine ξ * (1 - riemannZeta (critLine ξ) / riemannZeta (critLine ξ + ε))

theorem zeta_critLine_add_ne_zero (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (ξ : ℝ) : riemannZeta (critLine ξ + ε) ≠ 0 := by
  apply riemannZeta_ne_zero_of_rh hRH
  · simp [critLine_re]
    linarith
  · intro h
    have := congrArg Complex.re h
    simp [critLine_re] at this
    linarith

theorem continuous_termA (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    Continuous (termA ε) := by
  have h1 : Continuous (fun ξ : ℝ => 1 / critLine ξ) :=
    (continuous_critLine.inv₀ critLine_ne_zero).congr fun ξ => (one_div _).symm
  have h2 : Continuous (fun ξ : ℝ => riemannZeta (critLine ξ) / riemannZeta (critLine ξ + ε)) :=
    continuous_zeta_critLine.div (continuous_zeta_critLine_add (by linarith))
      (zeta_critLine_add_ne_zero hRH hε hε')
  have h3 : Continuous (fun ξ : ℝ => 1 / critLine ξ *
      (1 - riemannZeta (critLine ξ) / riemannZeta (critLine ξ + ε))) :=
    h1.mul (continuous_const.sub h2)
  exact h3

theorem norm_termA_sq_le (hRH : RiemannHypothesis) {C : ℝ}
    (hCb : ∀ e : ℝ, 0 < e → e ≤ 1 / 4 → ∀ s : ℂ, s.re = 1 / 2 →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (1 / 8 : ℝ) * ‖riemannZeta (s + e)‖)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (ξ : ℝ) :
    ‖termA ε ξ‖ ^ 2 ≤ (1 + C) ^ 2 * critWeight (1 / 4) ξ := by
  set s := critLine ξ with hs
  set P : ℝ := (1 + |s.im|) ^ (1 / 8 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  have hz : riemannZeta (s + ε) ≠ 0 := zeta_critLine_add_ne_zero hRH hε hε' ξ
  have hzpos : 0 < ‖riemannZeta (s + ε)‖ := norm_pos_iff.mpr hz
  have hratio : ‖riemannZeta s / riemannZeta (s + ε)‖ ≤ C * P := by
    rw [norm_div, div_le_iff₀ hzpos]
    exact hCb ε hε hε' s (critLine_re ξ)
  have h1 : ‖1 - riemannZeta s / riemannZeta (s + ε)‖ ≤ (1 + C) * P := by
    calc ‖1 - riemannZeta s / riemannZeta (s + ε)‖
        ≤ ‖(1 : ℂ)‖ + ‖riemannZeta s / riemannZeta (s + ε)‖ := norm_sub_le _ _
      _ ≤ 1 + C * P := by rw [norm_one]; linarith
      _ ≤ (1 + C) * P := by nlinarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr (critLine_ne_zero ξ)
  have hA : ‖termA ε ξ‖ ≤ (1 + C) * P / ‖s‖ := by
    unfold termA
    rw [← hs, norm_mul, norm_div, norm_one, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 hsn.le
  have hP2 : P ^ 2 = (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  unfold critWeight
  rw [← hs]
  calc ‖termA ε ξ‖ ^ 2 ≤ ((1 + C) * P / ‖s‖) ^ 2 := by gcongr
    _ = (1 + C) ^ 2 * (P ^ 2 / ‖s‖ ^ 2) := by ring
    _ = (1 + C) ^ 2 * ((1 + |s.im|) ^ (1 / 4 : ℝ) / ‖s‖ ^ 2) := by rw [hP2]

theorem tendsto_termA_of_ne_zero {ξ : ℝ} (hξ : riemannZeta (critLine ξ) ≠ 0) :
    Tendsto (fun ε : ℝ => ‖termA ε ξ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun ε : ℝ => riemannZeta (critLine ξ + ε)) (𝓝 0)
      (𝓝 (riemannZeta (critLine ξ))) := by
    have hc : ContinuousAt (fun ε : ℝ => riemannZeta (critLine ξ + ε)) 0 :=
      ContinuousAt.comp_of_eq (g := riemannZeta) (f := fun ε : ℝ => critLine ξ + ε)
        (differentiableAt_riemannZeta (critLine_ne_one ξ)).continuousAt (by fun_prop)
        (by simp)
    have h := hc.tendsto
    rwa [Complex.ofReal_zero, add_zero] at h
  have hr : Tendsto (fun ε : ℝ => riemannZeta (critLine ξ) / riemannZeta (critLine ξ + ε))
      (𝓝 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := riemannZeta (critLine ξ))).div hz hξ
    rwa [div_self hξ] at h
  have hA : Tendsto (fun ε : ℝ => termA ε ξ) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 1 / critLine ξ)).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).sub hr)
    rw [sub_self, mul_zero] at h
    exact h
  have h2 := (hA.norm.pow 2).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using h2

/-- **르베그 지배 정리.** 리만 가설 아래 `ε → 0⁺` 에서 `∫ ‖s⁻¹ (1 - ζ(s)/ζ(s+ε))‖² dξ → 0`. -/
theorem tendsto_integral_termA (hRH : RiemannHypothesis) :
    Tendsto (fun ε : ℝ => ∫ ξ, ‖termA ε ξ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hCb⟩ := zeta_shift_ratio_of_rh hRH
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 4) := Ioc_mem_nhdsGT (by norm_num)
  have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (F := fun ε ξ => ‖termA ε ξ‖ ^ 2) (f := fun _ => (0 : ℝ))
    (fun ξ => (1 + C) ^ 2 * critWeight (1 / 4) ξ) ?_ ?_
    ((integrable_critWeight (by norm_num)).const_mul _) ?_
  · simpa using h
  · filter_upwards [hev] with ε hε
    exact ((continuous_termA hRH hε.1 hε.2).norm.pow 2).aestronglyMeasurable
  · filter_upwards [hev] with ε hε
    refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_termA_sq_le hRH hCb hε.1 hε.2 ξ
  · filter_upwards [ae_zeta_critLine_ne_zero] with ξ hξ
    exact tendsto_termA_of_ne_zero hξ

theorem integrable_termA_sq (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    Integrable (fun ξ => ‖termA ε ξ‖ ^ 2) := by
  obtain ⟨C, hC, hCb⟩ := zeta_shift_ratio_of_rh hRH
  refine ((integrable_critWeight (r := 1 / 4) (by norm_num)).const_mul ((1 + C) ^ 2)).mono'
    ((continuous_termA hRH hε hε').norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_termA_sq_le hRH hCb hε hε' ξ

/-! ## 4. `ζ(1+ε)⁻¹ → 0` -/

theorem tendsto_inv_zeta_one_add :
    Tendsto (fun ε : ℝ => (riemannZeta (1 + ε))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have h1 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
  have h2 := tendsto_mul_riemannZeta_one_add.comp h1
  have h3 := h0.mul (h2.inv₀ one_ne_zero)
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
  simp only [Function.comp_apply]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hε0, one_mul]

/-! ## 5. 잔차의 분해 -/

/-- 계수 `c_d = -μ(d) d^{-ε} e^{-d/X}`. -/
noncomputable def approxCoeff (ε X : ℝ) (d : ℕ) : ℂ :=
  -((ArithmeticFunction.moebius d : ℤ) : ℂ) * (d : ℂ) ^ (-(ε : ℂ)) * Complex.exp (-(d : ℂ) / X)

/-- 제곱인수 없는 `d < N` 의 집합. -/
def approxSupport (N : ℕ) : Finset ℕ := (Finset.range N).filter Squarefree

/-- `P_{X,N}(w) = ∑_{n < N} μ(n) n^{-w} e^{-n/X}`. -/
noncomputable def partialMob (X : ℝ) (w : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, smoothMobTerm X w n

theorem approxCoeff_mul (ε X : ℝ) (d : ℕ) (s : ℂ) :
    approxCoeff ε X d * ((d : ℂ) ^ (-s) - (d : ℂ)⁻¹) =
      -smoothMobTerm X (s + ε) d + smoothMobTerm X (1 + ε) d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [approxCoeff, smoothMobTerm, LSeries.term]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hds : (d : ℂ) ^ s ≠ 0 := fun h => hd' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hde : (d : ℂ) ^ (ε : ℂ) ≠ 0 := fun h => hd' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  simp only [approxCoeff, smoothMobTerm, LSeries.term_def, hd, ↓reduceIte]
  rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_add _ _ hd', Complex.cpow_add _ _ hd',
    Complex.cpow_one]
  field_simp
  ring

theorem sum_approxCoeff (ε X : ℝ) (N : ℕ) (s : ℂ) :
    ∑ d ∈ approxSupport N, approxCoeff ε X d * ((d : ℂ) ^ (-s) - (d : ℂ)⁻¹) =
      -partialMob X (s + ε) N + partialMob X (1 + ε) N := by
  rw [approxSupport, Finset.sum_filter, partialMob, partialMob, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  split_ifs with hsq
  · exact approxCoeff_mul ε X d s
  · have hμ : ArithmeticFunction.moebius d = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp [smoothMobTerm, LSeries.term, hμ]

/-! ## 6. 임계선 근사 -/

/-- 잔차의 분해 `residualMellin = A_ε + s⁻¹ ζ(s) R`. -/
theorem residualMellin_eq_termA_add (ε X : ℝ) (N : ℕ) (ξ : ℝ) :
    residualMellin (approxSupport N) (approxCoeff ε X) ξ =
      termA ε ξ + 1 / critLine ξ * (riemannZeta (critLine ξ) *
        (((riemannZeta (critLine ξ + ε))⁻¹ - smoothMob X (critLine ξ + ε)) +
          (smoothMob X (critLine ξ + ε) - partialMob X (critLine ξ + ε) N) +
          partialMob X (1 + ε) N)) := by
  rw [residualMellin, sum_approxCoeff, termA]
  ring

theorem norm_partialMob_one_add_le {ε X θ : ℝ} (hε : 0 < ε) (hX : 0 < X) {N : ℕ}
    (hεZ : ‖(riemannZeta (1 + ε))⁻¹‖ ≤ θ)
    (hXP : ‖smoothMob X (1 + ε) - (riemannZeta (1 + ε))⁻¹‖ ≤ θ) (hN : expTail X N ≤ θ) :
    ‖partialMob X (1 + ε) N‖ ≤ 3 * θ := by
  have h1 : ‖partialMob X (1 + ε) N - smoothMob X (1 + ε)‖ ≤ θ := by
    rw [norm_sub_rev]
    exact (norm_smoothMob_sub_sum_le hX (w := 1 + ε) (by simp; linarith) N).trans hN
  have hsplit : partialMob X (1 + ε) N = (partialMob X (1 + ε) N - smoothMob X (1 + ε)) +
      (smoothMob X (1 + ε) - (riemannZeta (1 + ε))⁻¹) + (riemannZeta (1 + ε))⁻¹ := by ring
  rw [hsplit]
  calc _ ≤ ‖partialMob X (1 + ε) N - smoothMob X (1 + ε)‖ +
          ‖smoothMob X (1 + ε) - (riemannZeta (1 + ε))⁻¹‖ + ‖(riemannZeta (1 + ε))⁻¹‖ :=
        norm_add₃_le
    _ ≤ θ + θ + θ := by gcongr
    _ = 3 * θ := by ring

/-- 점별 상계 `‖잔차‖² ≤ 2‖A_ε‖² + 2 C_Z² (5θ)² w_{1/2}`. -/
theorem norm_residualMellin_sq_le {CZ : ℝ}
    (hCZb : ∀ s : ℂ, s.re = 1 / 2 → ‖riemannZeta s‖ ≤ CZ * (1 + |s.im|) ^ (1 / 8 : ℝ))
    {ε X K θ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hX1 : 1 ≤ X)
    (hKb : ∀ X : ℝ, 1 ≤ X → ∀ w : ℂ, w.re = 1 / 2 + ε →
      ‖smoothMob X w - (riemannZeta w)⁻¹‖ ≤ K * X ^ (-ε / 2) * (1 + |w.im|) ^ (1 / 8 : ℝ))
    (hθ0 : 0 < θ) (hεZ : ‖(riemannZeta (1 + ε))⁻¹‖ ≤ θ) (hXK : K * X ^ (-ε / 2) ≤ θ)
    (hXP : ‖smoothMob X (1 + ε) - (riemannZeta (1 + ε))⁻¹‖ ≤ θ) {N : ℕ}
    (hN : expTail X N ≤ θ) (ξ : ℝ) :
    ‖residualMellin (approxSupport N) (approxCoeff ε X) ξ‖ ^ 2 ≤
      2 * ‖termA ε ξ‖ ^ 2 + 2 * (CZ ^ 2 * (5 * θ) ^ 2 * critWeight (1 / 2) ξ) := by
  have hX0 : 0 < X := by linarith
  have hsre : (critLine ξ).re = 1 / 2 := critLine_re ξ
  have hP1 : 1 ≤ (1 + |(critLine ξ).im|) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg (critLine ξ).im]) (by norm_num)
  have hwre : (critLine ξ + ε).re = 1 / 2 + ε := by simp [hsre]
  have hwim : (critLine ξ + ε).im = (critLine ξ).im := by simp
  set P : ℝ := (1 + |(critLine ξ).im|) ^ (1 / 8 : ℝ) with hP
  have hβ : ‖(riemannZeta (critLine ξ + ε))⁻¹ - smoothMob X (critLine ξ + ε)‖ ≤ θ * P := by
    rw [norm_sub_rev]
    have h := hKb X hX1 (critLine ξ + ε) hwre
    rw [hwim] at h
    calc ‖smoothMob X (critLine ξ + ε) - (riemannZeta (critLine ξ + ε))⁻¹‖
        ≤ K * X ^ (-ε / 2) * P := h
      _ ≤ θ * P := by gcongr
  have hγ : ‖smoothMob X (critLine ξ + ε) - partialMob X (critLine ξ + ε) N‖ ≤ θ * P := by
    have h := norm_smoothMob_sub_sum_le hX0 (w := critLine ξ + ε) (by rw [hwre]; linarith) N
    calc _ ≤ expTail X N := h
      _ ≤ θ := hN
      _ ≤ θ * P := le_mul_of_one_le_right hθ0.le hP1
  have hδ : ‖partialMob X (1 + ε) N‖ ≤ 3 * θ * P := by
    calc ‖partialMob X (1 + ε) N‖ ≤ 3 * θ := norm_partialMob_one_add_le hε0 hX0 hεZ hXP hN
      _ = 3 * θ * 1 := by ring
      _ ≤ 3 * θ * P := by gcongr
  set R : ℂ := ((riemannZeta (critLine ξ + ε))⁻¹ - smoothMob X (critLine ξ + ε)) +
    (smoothMob X (critLine ξ + ε) - partialMob X (critLine ξ + ε) N) +
    partialMob X (1 + ε) N with hR
  have hRb : ‖R‖ ≤ 5 * θ * P := by
    calc ‖R‖ ≤ ‖(riemannZeta (critLine ξ + ε))⁻¹ - smoothMob X (critLine ξ + ε)‖ +
          ‖smoothMob X (critLine ξ + ε) - partialMob X (critLine ξ + ε) N‖ +
          ‖partialMob X (1 + ε) N‖ := norm_add₃_le
      _ ≤ θ * P + θ * P + 3 * θ * P := by gcongr
      _ = 5 * θ * P := by ring
  have hζ : ‖riemannZeta (critLine ξ)‖ ≤ CZ * P := hCZb (critLine ξ) hsre
  have hsn : 0 < ‖critLine ξ‖ := norm_pos_iff.mpr (critLine_ne_zero ξ)
  have hP4 : P ^ 4 = (1 + |(critLine ξ).im|) ^ (1 / 2 : ℝ) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set Y : ℂ := 1 / critLine ξ * (riemannZeta (critLine ξ) * R) with hYdef
  have hY : ‖Y‖ ^ 2 ≤ CZ ^ 2 * (5 * θ) ^ 2 * critWeight (1 / 2) ξ := by
    rw [hYdef, norm_mul, norm_mul, norm_div, norm_one]
    unfold critWeight
    rw [← hP4]
    have hCZP : 0 ≤ CZ * P := (norm_nonneg _).trans hζ
    calc (1 / ‖critLine ξ‖ * (‖riemannZeta (critLine ξ)‖ * ‖R‖)) ^ 2
        ≤ (1 / ‖critLine ξ‖ * (CZ * P * (5 * θ * P))) ^ 2 := by gcongr
      _ = CZ ^ 2 * (5 * θ) ^ 2 * (P ^ 4 / ‖critLine ξ‖ ^ 2) := by
          field_simp
  rw [residualMellin_eq_termA_add]
  have hn : ‖termA ε ξ + Y‖ ≤ ‖termA ε ξ‖ + ‖Y‖ := norm_add_le _ _
  have ha := norm_nonneg (termA ε ξ)
  have hb := norm_nonneg Y
  calc ‖termA ε ξ + Y‖ ^ 2 ≤ (‖termA ε ξ‖ + ‖Y‖) ^ 2 := by gcongr
    _ ≤ 2 * ‖termA ε ξ‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖termA ε ξ‖ - ‖Y‖)]
    _ ≤ 2 * ‖termA ε ξ‖ ^ 2 + 2 * (CZ ^ 2 * (5 * θ) ^ 2 * critWeight (1 / 2) ξ) := by gcongr

/-- **리만 가설에서 임계선 근사로.** 리만 가설이 성립하면 `CriticalLineZetaApprox` 이다.
계수는 `c_d = -μ(d) d^{-ε} e^{-d/X}` (`d < N`, 제곱인수 없음) 이고, 잔차는
`s⁻¹(1 - ζ(s)/ζ(s+ε))` 와 `s⁻¹ ζ(s) R` 로 나뉜다
(`R = (ζ(s+ε)⁻¹ - P_X(s+ε)) + (P_X(s+ε) - P_{X,N}(s+ε)) + P_{X,N}(1+ε)`). -/
theorem criticalLineZetaApprox_of_rh (hRH : RiemannHypothesis) : CriticalLineZetaApprox := by
  intro target htarget
  obtain ⟨CZ, hCZ, hCZb⟩ := zeta_half_line_bound hRH
  have hJ0 : 0 ≤ ∫ ξ, critWeight (1 / 2) ξ := integral_nonneg (critWeight_nonneg _)
  obtain ⟨θ, hθ0, hθJ⟩ : ∃ θ : ℝ, 0 < θ ∧
      2 * (CZ ^ 2 * (5 * θ) ^ 2 * ∫ ξ, critWeight (1 / 2) ξ) ≤ target / 2 := by
    set J : ℝ := ∫ ξ, critWeight (1 / 2) ξ
    refine ⟨Real.sqrt (target / (100 * CZ ^ 2 * (J + 1))),
      Real.sqrt_pos.mpr (by positivity), ?_⟩
    have hsq : Real.sqrt (target / (100 * CZ ^ 2 * (J + 1))) ^ 2 =
        target / (100 * CZ ^ 2 * (J + 1)) := Real.sq_sqrt (by positivity)
    have e : 2 * (CZ ^ 2 * (5 * Real.sqrt (target / (100 * CZ ^ 2 * (J + 1)))) ^ 2 * J) =
        target / 2 * (J / (J + 1)) := by
      rw [mul_pow, hsq]
      field_simp
      ring
    rw [e]
    have : J / (J + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  obtain ⟨ε, ⟨hεA, hεZ⟩, hε0, hε1⟩ : ∃ ε : ℝ, (∫ ξ, ‖termA ε ξ‖ ^ 2 < target / 4 ∧
      ‖(riemannZeta (1 + ε))⁻¹‖ ≤ θ) ∧ 0 < ε ∧ ε ≤ 1 / 4 := by
    have h1 := (tendsto_integral_termA hRH).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < target / 4))
    have h2' := tendsto_inv_zeta_one_add.norm
    rw [norm_zero] at h2'
    have h2 := h2'.eventually (ge_mem_nhds hθ0)
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 4) := Ioc_mem_nhdsGT (by norm_num)
    obtain ⟨ε, ⟨hA, hZ⟩, hI⟩ := ((h1.and h2).and h3).exists
    exact ⟨ε, ⟨hA, hZ⟩, hI.1, hI.2⟩
  obtain ⟨K, hK0, hKb⟩ := norm_smoothMob_sub_inv_zeta_le hRH hε0 hε1
  have hre1 : 1 < ((1 : ℂ) + (ε : ℂ)).re := by simp; linarith
  obtain ⟨X, hX1, hXK, hXP⟩ : ∃ X : ℝ, 1 ≤ X ∧ K * X ^ (-ε / 2) ≤ θ ∧
      ‖smoothMob X (1 + ε) - (riemannZeta (1 + ε))⁻¹‖ ≤ θ := by
    have h1 : Tendsto (fun X : ℝ => K * X ^ (-ε / 2)) atTop (𝓝 0) := by
      have e : (-ε / 2 : ℝ) = -(ε / 2) := by ring
      have := (tendsto_rpow_neg_atTop (y := ε / 2) (by linarith)).const_mul K
      rw [mul_zero] at this
      simpa only [e] using this
    have h2 : Tendsto (fun X : ℝ => ‖smoothMob X (1 + ε) - (riemannZeta (1 + ε))⁻¹‖) atTop
        (𝓝 0) := by
      have := ((tendsto_smoothMob_atTop hre1).sub_const (riemannZeta (1 + ε))⁻¹).norm
      rwa [sub_self, norm_zero] at this
    obtain ⟨X, ⟨hX1, hXK⟩, hXP⟩ := (((eventually_ge_atTop 1).and
      (h1.eventually (ge_mem_nhds hθ0))).and (h2.eventually (ge_mem_nhds hθ0))).exists
    exact ⟨X, hX1, hXK, hXP⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, expTail X N ≤ θ :=
    ((tendsto_expTail X).eventually (ge_mem_nhds hθ0)).exists
  refine ⟨approxSupport N, approxCoeff ε X, fun d hd => (Finset.mem_filter.mp hd).2, ?_⟩
  have hint1 := (integrable_termA_sq hRH hε0 hε1).const_mul 2
  have hint2 := ((integrable_critWeight (r := 1 / 2) (by norm_num)).const_mul
    (CZ ^ 2 * (5 * θ) ^ 2)).const_mul 2
  have hmono : ∫ ξ, ‖residualMellin (approxSupport N) (approxCoeff ε X) ξ‖ ^ 2
      ≤ ∫ ξ, (2 * ‖termA ε ξ‖ ^ 2 + 2 * (CZ ^ 2 * (5 * θ) ^ 2 * critWeight (1 / 2) ξ)) := by
    refine integral_mono_of_nonneg ?_ (hint1.add hint2) ?_
    · exact Eventually.of_forall fun ξ => by positivity
    · exact Eventually.of_forall fun ξ =>
        norm_residualMellin_sq_le hCZb hε0 hε1 hX1 hKb hθ0 hεZ hXK hXP hN ξ
  have heq : ∫ ξ, (2 * ‖termA ε ξ‖ ^ 2 + 2 * (CZ ^ 2 * (5 * θ) ^ 2 * critWeight (1 / 2) ξ)) =
      2 * (∫ ξ, ‖termA ε ξ‖ ^ 2) + 2 * (CZ ^ 2 * (5 * θ) ^ 2 * ∫ ξ, critWeight (1 / 2) ξ) := by
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, integral_const_mul]
  linarith

/-! ## 7. 조건 없는 동치 -/

/-- **바에즈–두아르테 필요 방향.** `BaezDuarteNecessity` (리만 가설이면 `h` 가 제곱인수 없는 `D_a τ̄` 들의
생성 공간의 폐포에 속한다) 가 성립한다. -/
theorem baezDuarteNecessity_holds : BaezDuarteNecessity :=
  baezDuarteNecessity_of_criticalLineApprox criticalLineZetaApprox_of_rh

/-- `RiemannHypothesis ↔ CriticalLineZetaApprox`. -/
theorem riemannHypothesis_iff_criticalLineZetaApprox :
    RiemannHypothesis ↔ CriticalLineZetaApprox :=
  ⟨criticalLineZetaApprox_of_rh, riemannHypothesis_of_criticalLineZetaApprox⟩

/-- **정리 7(f).** `RiemannHypothesis ↔ Tendsto dK atTop (𝓝 0) ↔ h ∈ closure (⋃_{K ≥ 1} 𝒲_K)`. -/
theorem riemannHypothesis_bridge :
    (RiemannHypothesis ↔ Tendsto dK atTop (𝓝 0)) ∧
      (Tendsto dK atTop (𝓝 0) ↔ hLp ∈ closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar))) :=
  bridge_of_baezDuarteNecessity baezDuarteNecessity_holds

theorem riemannHypothesis_iff_tendsto_dK : RiemannHypothesis ↔ Tendsto dK atTop (𝓝 0) :=
  riemannHypothesis_bridge.1

/-- `RiemannHypothesis ↔ [h] = 0` (축약 코호몰로지 `H_* ⧸ closedImage` 의 류). -/
theorem riemannHypothesis_iff_cls_eq_zero : RiemannHypothesis ↔ Reduced.cls = 0 :=
  Reduced.riemannHypothesis_iff_cls_eq_zero_of_baezDuarte baezDuarteNecessity_holds

end Gear.PD.Ch2.RH.CriticalApprox

/-! ## 쓰인 공리 -/

