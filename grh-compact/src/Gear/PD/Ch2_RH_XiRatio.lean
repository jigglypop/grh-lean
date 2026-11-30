-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_GammaVertical
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# 제2장: 완비 제타의 비와 임계선 이동

이름공간은 `Gear.PD.Ch2.RH.XiRatio` 이다. `Ξ(s) = s(s-1)Λ₀(s) + 1` 로 둔다
(`Λ₀` 는 정함수, `Ξ(1-s) = Ξ(s)`).

* `xiEntire_eq_zeta`: `Re s > 0`, `s ≠ 1` 에서 `Ξ(s) = s(s-1) Γℝ(s) ζ(s)`.
* `xiEntire_conj`: `Re s > 0` 에서 `Ξ(s̄) = conj Ξ(s)`.
* `xiEntire_ne_zero_of_rh`: 리만 가설 아래 `Re s > 1/2` 에서 `Ξ(s) ≠ 0`.
* `xi_right_line_bound`: `11/8 ≤ Re s₁ ≤ Re s₂ ≤ 13/8` (허수부 같음) 에서 `‖Ξ(s₁)‖ ≤ C_R ‖Ξ(s₂)‖`.
* `xi_growth_bound`: 리만 가설 아래 띠 안에서 `‖Ξ(s₁)‖ ≤ M |Im s₁|² ‖Ξ(s₁ + e)‖`.
* `norm_xi_le_shift`: 리만 가설 아래 `q(z) = Ξ(a+z)/Ξ(1-a+z)` (`a = 1/2 - e/2`) 에 대한
  띠 `0 ≤ Re z ≤ 1` 의 프라그멘–린델뢰프 정리 (왼쪽 선 `|q| = 1`, 오른쪽 선 `|q| ≤ C_R`) 로
  `Re s = 1/2`, `0 < e ≤ 1/4` 에서 `‖Ξ(s)‖ ≤ C₀ ‖Ξ(s + e)‖`.
* `zeta_shift_ratio_of_rh`: 리만 가설 아래 `‖ζ(s)‖ ≤ C (1+|Im s|)^{1/8} ‖ζ(s + e)‖`
  (`Re s = 1/2`, `0 < e ≤ 1/4`, `C` 는 `e` 에 무관).
-/

section

namespace Gear.PD.Ch2.RH.XiRatio

open Gear.PD.Ch2.RH.ZetaGrowth Gear.PD.Ch2.RH.MobiusSum
open Gear.PD.Ch2.RH.GammaVertical
open Complex Filter Topology Set Asymptotics
open scoped ComplexConjugate

/-- `Ξ(s) = s(s-1)Λ₀(s) + 1`. -/
noncomputable def xiEntire (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xiEntire : Differentiable ℂ xiEntire := by
  have h := differentiable_completedZeta₀
  unfold xiEntire
  fun_prop

theorem xiEntire_one_sub (s : ℂ) : xiEntire (1 - s) = xiEntire s := by
  unfold xiEntire
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xiEntire_one : xiEntire 1 = 1 := by
  simp [xiEntire]

theorem xiEntire_eq_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xiEntire s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hΓ := Gammaℝ_ne_zero_of_re_pos hs
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  unfold xiEntire
  field_simp
  ring

theorem xiEntire_conj {s : ℂ} (hs : 0 < s.re) : xiEntire (conj s) = conj (xiEntire s) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [xiEntire_one]
  have hcs : 0 < (conj s).re := by rwa [Complex.conj_re]
  have hcs1 : conj s ≠ 1 := fun h => hs1 (by simpa using congrArg conj h)
  rw [xiEntire_eq_zeta hcs hcs1, xiEntire_eq_zeta hs hs1, Gammaℝ_conj, riemannZeta_conj hs1]
  simp [map_mul, map_sub, map_one]

theorem xiEntire_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    xiEntire s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [xiEntire_one]
    exact one_ne_zero
  have hs0' : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs0'
    exact lt_irrefl _ hs0'
  rw [xiEntire_eq_zeta hs0' hs1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
    (Gammaℝ_ne_zero_of_re_pos hs0')) (riemannZeta_ne_zero_of_rh hRH hs hs1)

theorem norm_Gammaℝ (s : ℂ) :
    ‖Gammaℝ s‖ = Real.pi ^ (-s.re / 2) * ‖Complex.Gamma (s / 2)‖ := by
  rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 2
  simp [Complex.neg_re]

theorem norm_Gammaℝ_le_of_re_le {s₁ s₂ : ℂ} (him : s₁.im = s₂.im) (h1 : 1 / 4 ≤ s₁.re)
    (h12 : s₁.re ≤ s₂.re) (h2 : s₂.re ≤ 7 / 4) :
    ‖Gammaℝ s₁‖ ≤ Real.pi ^ ((s₂.re - s₁.re) / 2) * gammaRatioConst * ‖Gammaℝ s₂‖ := by
  rw [norm_Gammaℝ, norm_Gammaℝ]
  have hΓ := norm_Gamma_le_of_re_le (w₁ := s₁ / 2) (w₂ := s₂ / 2) (by simp [him])
    (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have hπ : Real.pi ^ (-s₁.re / 2) =
      Real.pi ^ ((s₂.re - s₁.re) / 2) * Real.pi ^ (-s₂.re / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    ring_nf
  rw [hπ]
  have := gammaRatioConst_pos
  calc Real.pi ^ ((s₂.re - s₁.re) / 2) * Real.pi ^ (-s₂.re / 2) * ‖Complex.Gamma (s₁ / 2)‖
      ≤ Real.pi ^ ((s₂.re - s₁.re) / 2) * Real.pi ^ (-s₂.re / 2) *
          (gammaRatioConst * ‖Complex.Gamma (s₂ / 2)‖) := by gcongr
    _ = Real.pi ^ ((s₂.re - s₁.re) / 2) * gammaRatioConst *
          (Real.pi ^ (-s₂.re / 2) * ‖Complex.Gamma (s₂ / 2)‖) := by ring

theorem pi_rpow_le_four {x : ℝ} (h1 : x ≤ 1) : Real.pi ^ x ≤ 4 := by
  have hπ1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  calc Real.pi ^ x ≤ Real.pi ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hπ1 h1
    _ = Real.pi := Real.rpow_one _
    _ ≤ 4 := Real.pi_le_four

theorem norm_le_norm_of_re_le {u v : ℂ} (him : u.im = v.im) (h0 : 0 ≤ u.re) (h : u.re ≤ v.re) :
    ‖u‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, him]
  nlinarith [h0, h]

/-- 오른쪽 세로선 `11/8 ≤ Re s₁ ≤ Re s₂ ≤ 13/8` 에서 `‖Ξ(s₁)‖ ≤ C_R ‖Ξ(s₂)‖`. -/
theorem xi_right_line_bound :
    ∃ CR : ℝ, 1 ≤ CR ∧ ∀ s₁ s₂ : ℂ, s₁.im = s₂.im → 11 / 8 ≤ s₁.re → s₁.re ≤ s₂.re →
      s₂.re ≤ 13 / 8 → ‖xiEntire s₁‖ ≤ CR * ‖xiEntire s₂‖ := by
  obtain ⟨C₁, hC₁, hC₁b⟩ := zeta_bounded_right_of_one (3 / 8) (by norm_num)
  obtain ⟨C₂, hC₂, hC₂b⟩ := inv_zeta_bounded_right_of_one (3 / 8) (by norm_num)
  refine ⟨max 1 (4 * gammaRatioConst * C₁ * C₂), le_max_left _ _,
    fun s₁ s₂ him h1 h12 h2 => ?_⟩
  have hs₁0 : 0 < s₁.re := by linarith
  have hs₂0 : 0 < s₂.re := by linarith
  have hs₁1 : s₁ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at h1
    norm_num at h1
  have hs₂1 : s₂ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at h12
    linarith
  rw [xiEntire_eq_zeta hs₁0 hs₁1, xiEntire_eq_zeta hs₂0 hs₂1]
  simp only [norm_mul]
  have hn1 : ‖s₁‖ ≤ ‖s₂‖ := norm_le_norm_of_re_le him (by linarith) h12
  have hn2 : ‖s₁ - 1‖ ≤ ‖s₂ - 1‖ :=
    norm_le_norm_of_re_le (by simp [him]) (by simp; linarith) (by simp; linarith)
  have hK := gammaRatioConst_pos
  have hG : ‖Gammaℝ s₁‖ ≤ 4 * gammaRatioConst * ‖Gammaℝ s₂‖ := by
    have h := norm_Gammaℝ_le_of_re_le him (by linarith) h12 (by linarith)
    have hp : Real.pi ^ ((s₂.re - s₁.re) / 2) ≤ 4 := pi_rpow_le_four (by linarith)
    calc ‖Gammaℝ s₁‖ ≤ Real.pi ^ ((s₂.re - s₁.re) / 2) * gammaRatioConst * ‖Gammaℝ s₂‖ := h
      _ ≤ 4 * gammaRatioConst * ‖Gammaℝ s₂‖ := by gcongr
  have hζ1 : ‖riemannZeta s₁‖ ≤ C₁ := hC₁b s₁ (by linarith)
  have hζ2 : 1 ≤ C₂ * ‖riemannZeta s₂‖ := by
    have h := hC₂b s₂ (by linarith)
    have hz : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    rw [norm_inv] at h
    have hpos : 0 < ‖riemannZeta s₂‖ := norm_pos_iff.mpr hz
    rw [inv_le_iff_one_le_mul₀ hpos] at h
    linarith
  calc ‖s₁‖ * ‖s₁ - 1‖ * ‖Gammaℝ s₁‖ * ‖riemannZeta s₁‖
      ≤ ‖s₂‖ * ‖s₂ - 1‖ * (4 * gammaRatioConst * ‖Gammaℝ s₂‖) * C₁ := by gcongr
    _ = 4 * gammaRatioConst * C₁ * (‖s₂‖ * ‖s₂ - 1‖ * ‖Gammaℝ s₂‖) * 1 := by ring
    _ ≤ 4 * gammaRatioConst * C₁ * (‖s₂‖ * ‖s₂ - 1‖ * ‖Gammaℝ s₂‖) *
          (C₂ * ‖riemannZeta s₂‖) := by gcongr
    _ = 4 * gammaRatioConst * C₁ * C₂ *
          (‖s₂‖ * ‖s₂ - 1‖ * ‖Gammaℝ s₂‖ * ‖riemannZeta s₂‖) := by ring
    _ ≤ max 1 (4 * gammaRatioConst * C₁ * C₂) *
          (‖s₂‖ * ‖s₂ - 1‖ * ‖Gammaℝ s₂‖ * ‖riemannZeta s₂‖) := by
        gcongr
        exact le_max_right _ _

/-- 리만 가설 아래 `0 < e ≤ 1/4` 이면 띠 안에서 `‖Ξ(s₁)‖ ≤ M |Im s₁|² ‖Ξ(s₂)‖`
(`Re s₂ = Re s₁ + e`, `1/2 - e/2 ≤ Re s₁ ≤ 3/2`, `|Im s₁| ≥ 2`). -/
theorem xi_growth_bound (hRH : RiemannHypothesis) {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 4) :
    ∃ M : ℝ, ∀ s₁ s₂ : ℂ, s₁.im = s₂.im → s₂.re = s₁.re + e → 1 / 2 - e / 2 ≤ s₁.re →
      s₁.re ≤ 3 / 2 → 2 ≤ |s₁.im| → ‖xiEntire s₁‖ ≤ M * |s₁.im| ^ 2 * ‖xiEntire s₂‖ := by
  obtain ⟨B, hB, hBb⟩ := inv_zeta_le_mul_abs_im hRH (e / 2) (by linarith) (by linarith)
  obtain ⟨C₃, hC₃, hC₃b⟩ := zeta_poly_bound_in_strip
  refine ⟨4 * gammaRatioConst * (2 * 2 * (6 + C₃)) * B,
    fun s₁ s₂ him hre h1 h2 hy => ?_⟩
  have hy0 : 0 < |s₁.im| := by linarith
  have hy₂ : 2 ≤ |s₂.im| := by rw [← him]; exact hy
  have hs₁0 : 0 < s₁.re := by linarith
  have hs₂0 : 0 < s₂.re := by linarith
  have hs₁1 : s₁ ≠ 1 := by
    intro h
    rw [h, Complex.one_im, abs_zero] at hy
    linarith
  have hs₂1 : s₂ ≠ 1 := by
    intro h
    rw [h, Complex.one_im, abs_zero] at hy₂
    linarith
  set y := s₁.im with hy_def
  rw [xiEntire_eq_zeta hs₁0 hs₁1, xiEntire_eq_zeta hs₂0 hs₂1]
  simp only [norm_mul]
  have hn1 : ‖s₁‖ ≤ 2 * |y| := by
    have := Complex.norm_le_abs_re_add_abs_im s₁
    rw [abs_of_pos hs₁0] at this
    linarith
  have hn2 : ‖s₁ - 1‖ ≤ 2 * |y| := by
    have h := Complex.norm_le_abs_re_add_abs_im (s₁ - 1)
    rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    have : |s₁.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hn3 : |y| ≤ ‖s₂‖ := by
    have := Complex.abs_im_le_norm s₂
    rwa [← him] at this
  have hn4 : |y| ≤ ‖s₂ - 1‖ := by
    have := Complex.abs_im_le_norm (s₂ - 1)
    rwa [Complex.sub_im, Complex.one_im, sub_zero, ← him] at this
  have hK := gammaRatioConst_pos
  have hG : ‖Gammaℝ s₁‖ ≤ 4 * gammaRatioConst * ‖Gammaℝ s₂‖ := by
    have h := norm_Gammaℝ_le_of_re_le him (by linarith) (by linarith) (by linarith)
    have hp : Real.pi ^ ((s₂.re - s₁.re) / 2) ≤ 4 := pi_rpow_le_four (by linarith)
    calc ‖Gammaℝ s₁‖ ≤ Real.pi ^ ((s₂.re - s₁.re) / 2) * gammaRatioConst * ‖Gammaℝ s₂‖ := h
      _ ≤ 4 * gammaRatioConst * ‖Gammaℝ s₂‖ := by gcongr
  have hζ1 : ‖riemannZeta s₁‖ ≤ (6 + C₃) * |y| := by
    rcases le_or_gt s₁.re (1 / 2) with hr | hr
    · have h := norm_riemannZeta_le_left (z := s₁) (by linarith) hr hy
      nlinarith
    · have h := hC₃b s₁ hr.le (by linarith) hy
      have hp : |y| ^ (1 / 2 : ℝ) ≤ |y| := by
        calc |y| ^ (1 / 2 : ℝ) ≤ |y| ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = |y| := Real.rpow_one _
      nlinarith
  have hζ2 : 1 ≤ B * |y| * ‖riemannZeta s₂‖ := by
    have h := hBb s₂ (by linarith) (by linarith) hy₂
    rw [← him] at h
    have hz : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_rh hRH (by linarith) hs₂1
    rw [norm_inv] at h
    have hpos : 0 < ‖riemannZeta s₂‖ := norm_pos_iff.mpr hz
    rw [inv_le_iff_one_le_mul₀ hpos] at h
    linarith
  calc ‖s₁‖ * ‖s₁ - 1‖ * ‖Gammaℝ s₁‖ * ‖riemannZeta s₁‖
      ≤ (2 * |y|) * (2 * |y|) * (4 * gammaRatioConst * ‖Gammaℝ s₂‖) * ((6 + C₃) * |y|) := by
        gcongr
    _ = 4 * gammaRatioConst * (2 * 2 * (6 + C₃)) * |y| ^ 2 * (|y| * ‖Gammaℝ s₂‖) * 1 := by ring
    _ ≤ 4 * gammaRatioConst * (2 * 2 * (6 + C₃)) * |y| ^ 2 * (|y| * ‖Gammaℝ s₂‖) *
          (B * |y| * ‖riemannZeta s₂‖) := by gcongr
    _ = 4 * gammaRatioConst * (2 * 2 * (6 + C₃)) * B * |y| ^ 2 *
          (|y| * |y| * ‖Gammaℝ s₂‖ * ‖riemannZeta s₂‖) := by ring
    _ ≤ 4 * gammaRatioConst * (2 * 2 * (6 + C₃)) * B * |y| ^ 2 *
          (‖s₂‖ * ‖s₂ - 1‖ * ‖Gammaℝ s₂‖ * ‖riemannZeta s₂‖) := by gcongr

/-- 띠 안의 다항식 상계는 프라그멘–린델뢰프의 성장 조건을 준다. -/
theorem isBigO_strip_of_poly {f : ℂ → ℂ} {a b M T : ℝ}
    (h : ∀ z : ℂ, a < z.re → z.re < b → T ≤ |z.im| → ‖f z‖ ≤ M * |z.im| ^ 2) :
    f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
      fun z ↦ Real.exp (2 * Real.exp (1 * |z.im|)) := by
  refine IsBigO.of_bound (max M 0) ?_
  rw [Filter.eventually_inf_principal]
  have hev : ∀ᶠ z : ℂ in comap (_root_.abs ∘ im) atTop, max T 0 ≤ |z.im| := by
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max T 0)] with r hr z hz
    simp only [Function.comp_apply] at hz
    rw [hz]
    exact hr
  filter_upwards [hev] with z hz hzs
  have hz' : T ≤ |z.im| := le_trans (le_max_left _ _) hz
  have h1 := h z hzs.1 hzs.2 hz'
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle : |z.im| ≤ Real.exp |z.im| := by linarith [Real.add_one_le_exp |z.im|]
  have hy2 : |z.im| ^ 2 ≤ Real.exp (2 * Real.exp (1 * |z.im|)) := by
    calc |z.im| ^ 2 ≤ Real.exp |z.im| ^ 2 := by gcongr
      _ = Real.exp (2 * |z.im|) := by
          rw [← Real.exp_nat_mul]
          norm_num
      _ ≤ Real.exp (2 * Real.exp (1 * |z.im|)) := by
          rw [one_mul]
          gcongr
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  calc ‖f z‖ ≤ M * |z.im| ^ 2 := h1
    _ ≤ max M 0 * |z.im| ^ 2 := by gcongr; exact le_max_left _ _
    _ ≤ max M 0 * Real.exp (2 * Real.exp (1 * |z.im|)) := by gcongr

/-- **프라그멘–린델뢰프에 의한 Ξ 비.** 리만 가설 아래 `0 < e ≤ 1/4`, `Re s = 1/2` 에서
`‖Ξ(s)‖ ≤ C₀ ‖Ξ(s + e)‖` (`C₀` 는 `e` 와 `s` 에 무관). -/
theorem norm_xi_le_shift (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ e : ℝ, 0 < e → e ≤ 1 / 4 → ∀ s : ℂ, s.re = 1 / 2 →
      ‖xiEntire s‖ ≤ C₀ * ‖xiEntire (s + e)‖ := by
  obtain ⟨CR, hCR1, hCR⟩ := xi_right_line_bound
  refine ⟨CR, hCR1, fun e he he' s hs => ?_⟩
  set a : ℂ := ((1 / 2 - e / 2 : ℝ) : ℂ) with ha
  have hare : a.re = 1 / 2 - e / 2 := by simp [ha]
  have haim : a.im = 0 := by simp [ha]
  set q : ℂ → ℂ := fun z => xiEntire (a + z) / xiEntire ((1 - a) + z) with hq
  have hden : ∀ z : ℂ, 0 ≤ z.re → xiEntire ((1 - a) + z) ≠ 0 := by
    intro z hz
    apply xiEntire_ne_zero_of_rh hRH
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hare]
    linarith
  have hdiff : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ q z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z => xiEntire (a + z)) z :=
      (differentiable_xiEntire _).comp z (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun z => xiEntire ((1 - a) + z)) z :=
      (differentiable_xiEntire _).comp z (by fun_prop)
    exact h1.div h2 (hden z hz)
  have hfd : DiffContOnCl ℂ q (re ⁻¹' Ioo 0 1) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have hw' : w ∈ re ⁻¹' Icc (0 : ℝ) 1 :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage continuous_re) hw
    exact (hdiff w hw'.1).differentiableWithinAt
  obtain ⟨M, hM⟩ := xi_growth_bound hRH he he'
  have hpoly : ∀ z : ℂ, 0 < z.re → z.re < 1 → 2 ≤ |z.im| → ‖q z‖ ≤ M * |z.im| ^ 2 := by
    intro z hz0 hz1 hy
    have h := hM (a + z) ((1 - a) + z) (by simp [haim]) (by simp [hare]; ring)
      (by simp [hare]; linarith) (by simp [hare]; linarith) (by simp [haim]; exact hy)
    have hpos : 0 < ‖xiEntire ((1 - a) + z)‖ := norm_pos_iff.mpr (hden z hz0.le)
    simp only [hq]
    rw [norm_div, div_le_iff₀ hpos]
    have e1 : (a + z).im = z.im := by simp [haim]
    rw [e1] at h
    exact h
  have hB : ∃ c < Real.pi / (1 - 0), ∃ B, q =O[comap (_root_.abs ∘ im) atTop ⊓
      𝓟 (re ⁻¹' Ioo 0 1)] fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) :=
    ⟨1, by rw [sub_zero, div_one]; linarith [Real.two_le_pi], 2, isBigO_strip_of_poly hpoly⟩
  have hle_a : ∀ z : ℂ, z.re = 0 → ‖q z‖ ≤ CR := by
    intro z hz
    have hconj : 1 - (a + z) = conj ((1 - a) + z) := by
      apply Complex.ext
      · simp [hare, hz]
      · simp [haim]
    have hpos : 0 < ((1 - a) + z).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hare, hz]
      linarith
    have heq : ‖xiEntire (a + z)‖ = ‖xiEntire ((1 - a) + z)‖ := by
      rw [← xiEntire_one_sub (a + z), hconj, xiEntire_conj hpos, Complex.norm_conj]
    simp only [hq]
    rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr (hden z hz.ge))]
    exact hCR1
  have hle_b : ∀ z : ℂ, z.re = 1 → ‖q z‖ ≤ CR := by
    intro z hz
    have h := hCR (a + z) ((1 - a) + z) (by simp [haim]) (by simp [hare, hz]; linarith)
      (by simp [hare, hz]; linarith) (by simp [hare, hz]; linarith)
    have hpos : 0 < ‖xiEntire ((1 - a) + z)‖ := norm_pos_iff.mpr (hden z (by rw [hz]; norm_num))
    simp only [hq]
    rw [norm_div, div_le_iff₀ hpos]
    exact h
  set z₀ : ℂ := s - a with hz₀
  have hz0re : z₀.re = e / 2 := by
    rw [hz₀, Complex.sub_re, hs, hare]
    ring
  have hPL := PhragmenLindelof.vertical_strip (a := 0) (b := 1) (C := CR) (z := z₀) hfd hB
    hle_a hle_b (by rw [hz0re]; linarith) (by rw [hz0re]; linarith)
  have e1 : a + z₀ = s := by rw [hz₀]; ring
  have e2 : (1 - a) + z₀ = s + e := by
    rw [hz₀, ha]
    push_cast
    ring
  have hpos : 0 < ‖xiEntire ((1 - a) + z₀)‖ := norm_pos_iff.mpr (hden z₀ (by rw [hz0re]; linarith))
  simp only [hq] at hPL
  rw [norm_div, div_le_iff₀ hpos, e1, e2] at hPL
  exact hPL

/-- **핵심 보조정리.** 리만 가설 아래 `C > 0` 이 있어 `0 < e ≤ 1/4`, `Re s = 1/2` 에서
`‖ζ(s)‖ ≤ C (1+|Im s|)^{1/8} ‖ζ(s + e)‖`. -/
theorem zeta_shift_ratio_of_rh (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ e : ℝ, 0 < e → e ≤ 1 / 4 → ∀ s : ℂ, s.re = 1 / 2 →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ (1 / 8 : ℝ) * ‖riemannZeta (s + e)‖ := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := norm_xi_le_shift hRH
  have hK := gammaRatioConst_pos
  refine ⟨C₀ * (9 / 4) * gammaRatioConst, by positivity, fun e he he' s hs => ?_⟩
  have hξ := hC₀ e he he' s hs
  have hs0 : 0 < s.re := by rw [hs]; norm_num
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    norm_num at hs
  have hse_re : (s + e).re = 1 / 2 + e := by simp [hs]
  have hse_im : (s + e).im = s.im := by simp
  have hse0 : 0 < (s + e).re := by rw [hse_re]; linarith
  have hse1 : s + e ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hse_re, Complex.one_re] at this
    linarith
  rw [xiEntire_eq_zeta hs0 hs1, xiEntire_eq_zeta hse0 hse1] at hξ
  simp only [norm_mul] at hξ
  have hsn : 1 / 2 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rw [hs] at this
    norm_num at this
    linarith
  have hs1n : 1 / 2 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hs, Complex.one_re] at this
    norm_num at this
    linarith
  have hen : ‖(e : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg he.le]
    exact he'
  have hn1 : ‖s + e‖ ≤ 3 / 2 * ‖s‖ := by
    have := norm_add_le s (e : ℂ)
    linarith
  have hn2 : ‖s + e - 1‖ ≤ 3 / 2 * ‖s - 1‖ := by
    have h := norm_add_le (s - 1) (e : ℂ)
    rw [show s - 1 + (e : ℂ) = s + e - 1 by ring] at h
    linarith
  have hG : ‖Gammaℝ (s + e)‖ ≤ gammaRatioConst * (1 + |s.im|) ^ (1 / 8 : ℝ) * ‖Gammaℝ s‖ := by
    rw [norm_Gammaℝ, norm_Gammaℝ]
    have hΓ := norm_Gamma_ratio_le (w₁ := (s + e) / 2) (w₂ := s / 2) (by simp)
      (by simp [hs]; linarith) (by simp [hs]; linarith) (by simp [hs]; norm_num)
      (by simp [hs]; norm_num)
    have him2 : ((s + e) / 2).im = s.im / 2 := by simp
    have hre2 : ((s + e) / 2).re - (s / 2).re = e / 2 := by simp; ring
    rw [him2, hre2] at hΓ
    have hpw : (1 + |s.im / 2|) ^ (e / 2) ≤ (1 + |s.im|) ^ (1 / 8 : ℝ) := by
      have hb : 1 + |s.im / 2| ≤ 1 + |s.im| := by
        rw [abs_div, abs_two]
        linarith [abs_nonneg s.im]
      calc (1 + |s.im / 2|) ^ (e / 2) ≤ (1 + |s.im|) ^ (e / 2) :=
            Real.rpow_le_rpow (by positivity) hb (by linarith)
        _ ≤ (1 + |s.im|) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by linarith)
    have hπ : Real.pi ^ (-(s + e).re / 2) ≤ Real.pi ^ (-s.re / 2) := by
      rw [hse_re, hs]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
    calc Real.pi ^ (-(s + e).re / 2) * ‖Complex.Gamma ((s + e) / 2)‖
        ≤ Real.pi ^ (-s.re / 2) *
            (gammaRatioConst * (1 + |s.im|) ^ (1 / 8 : ℝ) * ‖Complex.Gamma (s / 2)‖) := by
          gcongr
          calc ‖Complex.Gamma ((s + e) / 2)‖
              ≤ gammaRatioConst * (1 + |s.im / 2|) ^ (e / 2) * ‖Complex.Gamma (s / 2)‖ := hΓ
            _ ≤ gammaRatioConst * (1 + |s.im|) ^ (1 / 8 : ℝ) * ‖Complex.Gamma (s / 2)‖ := by
                gcongr
      _ = gammaRatioConst * (1 + |s.im|) ^ (1 / 8 : ℝ) *
            (Real.pi ^ (-s.re / 2) * ‖Complex.Gamma (s / 2)‖) := by ring
  have hΓ0 : 0 < ‖Gammaℝ s‖ := norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos hs0)
  have hden : 0 < ‖s‖ * ‖s - 1‖ * ‖Gammaℝ s‖ := by
    have : 0 < ‖s‖ := by linarith
    have : 0 < ‖s - 1‖ := by linarith
    positivity
  set P : ℝ := (1 + |s.im|) ^ (1 / 8 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have key : ‖s‖ * ‖s - 1‖ * ‖Gammaℝ s‖ * ‖riemannZeta s‖ ≤
      ‖s‖ * ‖s - 1‖ * ‖Gammaℝ s‖ * (C₀ * (9 / 4) * gammaRatioConst * P *
        ‖riemannZeta (s + e)‖) := by
    calc ‖s‖ * ‖s - 1‖ * ‖Gammaℝ s‖ * ‖riemannZeta s‖
        ≤ C₀ * (‖s + e‖ * ‖s + e - 1‖ * ‖Gammaℝ (s + e)‖ * ‖riemannZeta (s + e)‖) := hξ
      _ ≤ C₀ * ((3 / 2 * ‖s‖) * (3 / 2 * ‖s - 1‖) * (gammaRatioConst * P * ‖Gammaℝ s‖) *
            ‖riemannZeta (s + e)‖) := by gcongr
      _ = ‖s‖ * ‖s - 1‖ * ‖Gammaℝ s‖ * (C₀ * (9 / 4) * gammaRatioConst * P *
            ‖riemannZeta (s + e)‖) := by ring
  exact le_of_mul_le_mul_left key hden

end Gear.PD.Ch2.RH.XiRatio

/-! ## 쓰인 공리 -/

