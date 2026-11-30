-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_ZetaGrowth
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# 제2장: 매끈한 뫼비우스 합

이름공간은 `Gear.PD.Ch2.RH.MobiusSum` 이다. `F_X(w) = Γ(w) X^{w} / ζ(1+w)` 로 둔다.

* `smooth_mobius_mellin_identity`: `X ≥ 1` 에서
  `∑_{n ≥ 1} μ(n)/n · e^{-n/X} = (1/2π) ∫ F_X(2 + it) dt`
  (멜린 역변환 `e^{-u} = (1/2π) ∫ Γ(2+iy) u^{-(2+iy)} dy` 와 `∑ μ(n) n^{-s} = ζ(s)⁻¹` 의 합–적분 교환).
* `gamma_div_zeta_removable_at_zero`: `w → 0`, `w ≠ 0` 에서 `Γ(w)/ζ(1+w) → 1`.
* `smooth_mobius_contour_shift`: 리만 가설 아래 `0 < δ < 1/2`, `X ≥ 2` 에서
  `∑_{n ≥ 1} μ(n)/n · e^{-n/X} = (1/2π) ∫ F_X(-1/2 + δ + it) dt`
  (`w = 0` 에서 값 `1` 로 이은 `F_X` 의 직사각형 코시 정리, 가로변 상계 `‖F_X(x ± iT)‖ ≤ K T^{-2}`).
* `smooth_mobius_bound_of_rh`: 리만 가설 아래 `0 < δ < 1/2` 이면
  `‖∑_{n ≥ 1} μ(n)/n · e^{-n/X}‖ ≤ C X^{-1/2+δ}` (`X ≥ 2`).
* 감마 함수의 상계: `‖Γ(s)‖ ≤ Γ(Re s)`, `-1 < Re w ≤ 2` 에서 `‖Γ(w)‖ ‖w‖ ‖w+1‖ ‖w+2‖ ≤ 24`.
-/

section

namespace Gear.PD.Ch2.RH.MobiusSum

open Gear.PD.Ch2.RH.ZetaGrowth
open Complex Filter Topology MeasureTheory Set
open scoped ArithmeticFunction.Moebius Interval

/-! ## 감마 함수의 세로 방향 상계 -/

/-- `Re s > 0` 에서 `‖Γ(s)‖ ≤ Γ(Re s)`. -/
theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem real_Gamma_le_24 {u : ℝ} (h1 : 2 ≤ u) (h2 : u ≤ 5) : Real.Gamma u ≤ 24 := by
  have hseg : u ∈ segment ℝ (2 : ℝ) 5 := by
    rw [segment_eq_Icc (by norm_num)]
    exact ⟨h1, h2⟩
  have h := Real.convexOn_Gamma.le_on_segment (by norm_num : (2 : ℝ) ∈ Ioi 0)
    (by norm_num : (5 : ℝ) ∈ Ioi 0) hseg
  have h5 : Real.Gamma 5 = 24 := by
    have h := Real.Gamma_nat_eq_factorial 4
    have e : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
    rw [e] at h
    rw [h]
    norm_num [Nat.factorial]
  rw [Real.Gamma_two, h5, max_eq_right (by norm_num : (1 : ℝ) ≤ 24)] at h
  exact h

/-- `-1 < Re w ≤ 2` 에서 `‖Γ(w)‖ ‖w‖ ‖w+1‖ ‖w+2‖ = ‖Γ(w+3)‖ ≤ Γ(Re w + 3) ≤ 24`. -/
theorem norm_Gamma_mul_le {w : ℂ} (h1 : -1 < w.re) (h2 : w.re ≤ 2) :
    ‖Complex.Gamma w‖ * (‖w‖ * ‖w + 1‖ * ‖w + 2‖) ≤ 24 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [Complex.Gamma_zero]
  have hw1 : w + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hw2 : w + 1 + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have e1 := Complex.Gamma_add_one w hw0
  have e2 := Complex.Gamma_add_one (w + 1) hw1
  have e3 := Complex.Gamma_add_one (w + 1 + 1) hw2
  have hre : 0 < (w + 1 + 1 + 1).re := by simp; linarith
  have hb2 : Real.Gamma (w + 1 + 1 + 1).re ≤ 24 :=
    real_Gamma_le_24 (by simp; linarith) (by simp; linarith)
  have hfin : ‖(w + 1 + 1) * ((w + 1) * (w * Complex.Gamma w))‖ ≤ 24 := by
    have := (norm_Gamma_le_Gamma_re hre).trans hb2
    rwa [e3, e2, e1] at this
  calc ‖Complex.Gamma w‖ * (‖w‖ * ‖w + 1‖ * ‖w + 2‖)
      = ‖(w + 1 + 1) * ((w + 1) * (w * Complex.Gamma w))‖ := by
        rw [show w + 1 + 1 = w + 2 by ring]
        simp only [norm_mul]
        ring
    _ ≤ 24 := hfin

/-- `-1 < Re w ≤ 2` 에서 `‖Γ(w)‖ |Im w|^3 ≤ 24`. -/
theorem norm_Gamma_mul_abs_im_pow_le {w : ℂ} (h1 : -1 < w.re) (h2 : w.re ≤ 2) :
    ‖Complex.Gamma w‖ * |w.im| ^ 3 ≤ 24 := by
  have a0 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have a1 : |w.im| ≤ ‖w + 1‖ := by
    have := Complex.abs_im_le_norm (w + 1)
    simpa using this
  have a2 : |w.im| ≤ ‖w + 2‖ := by
    have := Complex.abs_im_le_norm (w + 2)
    simpa using this
  have hprod : |w.im| ^ 3 ≤ ‖w‖ * ‖w + 1‖ * ‖w + 2‖ := by
    have h01 : |w.im| * |w.im| ≤ ‖w‖ * ‖w + 1‖ :=
      mul_le_mul a0 a1 (abs_nonneg _) (norm_nonneg _)
    calc |w.im| ^ 3 = |w.im| * |w.im| * |w.im| := by ring
      _ ≤ ‖w‖ * ‖w + 1‖ * ‖w + 2‖ :=
        mul_le_mul h01 a2 (abs_nonneg _) (by positivity)
  calc ‖Complex.Gamma w‖ * |w.im| ^ 3 ≤ ‖Complex.Gamma w‖ * (‖w‖ * ‖w + 1‖ * ‖w + 2‖) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ 24 := norm_Gamma_mul_le h1 h2

theorem mul_one_add_sq_le_norm_mul {c y : ℝ} (hc1 : -1 < c) (hc0 : c ≠ 0) :
    min |c| 1 * min (1 + c) 1 * (1 + y ^ 2) ≤ ‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖ := by
  have ha : 0 < min |c| 1 := lt_min (abs_pos.mpr hc0) one_pos
  have hb : 0 < min (1 + c) 1 := lt_min (by linarith) one_pos
  have ha1 : min |c| 1 ≤ |c| := min_le_left _ _
  have ha2 : min |c| 1 ≤ 1 := min_le_right _ _
  have hb1 : min (1 + c) 1 ≤ 1 + c := min_le_left _ _
  have hb2 : min (1 + c) 1 ≤ 1 := min_le_right _ _
  have hn1 : ‖(c : ℂ) + y * I‖ ^ 2 = c ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hn2 : ‖(c : ℂ) + y * I + 1‖ ^ 2 = (1 + c) ^ 2 + y ^ 2 := by
    have : (c : ℂ) + y * I + 1 = ((1 + c : ℝ) : ℂ) + y * I := by push_cast; ring
    rw [this, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hsq1 : (min |c| 1) ^ 2 * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
    have h1 : (min |c| 1) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs c]
      exact pow_le_pow_left₀ ha.le ha1 2
    have h2 : (min |c| 1) ^ 2 ≤ 1 := by
      nlinarith
    nlinarith [sq_nonneg y]
  have hsq2 : (min (1 + c) 1) ^ 2 * (1 + y ^ 2) ≤ (1 + c) ^ 2 + y ^ 2 := by
    have h1 : (min (1 + c) 1) ^ 2 ≤ (1 + c) ^ 2 := pow_le_pow_left₀ hb.le hb1 2
    have h2 : (min (1 + c) 1) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg y]
  have hsq : (min |c| 1 * min (1 + c) 1 * (1 + y ^ 2)) ^ 2
      ≤ (‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖) ^ 2 := by
    calc (min |c| 1 * min (1 + c) 1 * (1 + y ^ 2)) ^ 2
        = ((min |c| 1) ^ 2 * (1 + y ^ 2)) * ((min (1 + c) 1) ^ 2 * (1 + y ^ 2)) := by ring
      _ ≤ (c ^ 2 + y ^ 2) * ((1 + c) ^ 2 + y ^ 2) :=
        mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
      _ = (‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖) ^ 2 := by rw [mul_pow, hn1, hn2]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

theorem norm_Gamma_line_mul_le {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 2) (hc0 : c ≠ 0) (y : ℝ) :
    ‖Complex.Gamma (c + y * I)‖ * (1 + |y|) ≤
      48 / (min |c| 1 * min (1 + c) 1) * (1 + y ^ 2)⁻¹ := by
  set w : ℂ := c + y * I with hw
  have hre : w.re = c := by simp [hw]
  have him : w.im = y := by simp [hw]
  have hG := norm_Gamma_mul_le (w := w) (by rw [hre]; exact hc1) (by rw [hre]; exact hc2)
  have hm := mul_one_add_sq_le_norm_mul (y := y) hc1 hc0
  have hmpos : 0 < min |c| 1 * min (1 + c) 1 :=
    mul_pos (lt_min (abs_pos.mpr hc0) one_pos) (lt_min (by linarith) one_pos)
  have h2 : 1 + |y| ≤ 2 * ‖w + 2‖ := by
    have hr := Complex.abs_re_le_norm (w + 2)
    have hi := Complex.abs_im_le_norm (w + 2)
    simp only [Complex.add_re, Complex.add_im, hre, him] at hr hi
    norm_num at hr hi
    rw [abs_of_pos (by linarith)] at hr
    linarith
  have hpos : 0 < (1 + y ^ 2) := by positivity
  have key : ‖Complex.Gamma w‖ * (1 + |y|) * (min |c| 1 * min (1 + c) 1 * (1 + y ^ 2)) ≤ 48 :=
    calc ‖Complex.Gamma w‖ * (1 + |y|) * (min |c| 1 * min (1 + c) 1 * (1 + y ^ 2))
        ≤ ‖Complex.Gamma w‖ * (2 * ‖w + 2‖) * (‖w‖ * ‖w + 1‖) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hm
            (by positivity) (by positivity)
      _ = 2 * (‖Complex.Gamma w‖ * (‖w‖ * ‖w + 1‖ * ‖w + 2‖)) := by ring
      _ ≤ 2 * 24 := by linarith
      _ = 48 := by norm_num
  rw [show 48 / (min |c| 1 * min (1 + c) 1) * (1 + y ^ 2)⁻¹
      = 48 / (min |c| 1 * min (1 + c) 1 * (1 + y ^ 2)) by field_simp,
    le_div_iff₀ (by positivity)]
  exact key

/-! ## 1. `Re w = 2` 위의 멜린 항등식 -/

theorem mellin_exp_neg {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp only [smul_eq_mul]
  ring

theorem mellinConvergent_exp_neg :
    MellinConvergent (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) ((2 : ℝ) : ℂ) := by
  have h := Complex.GammaIntegral_convergent (s := ((2 : ℝ) : ℂ)) (by simp)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  ring

theorem continuous_Gamma_line_two :
    Continuous (fun y : ℝ => Complex.Gamma (((2 : ℝ) : ℂ) + y * I)) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hd : DifferentiableAt ℂ Complex.Gamma (((2 : ℝ) : ℂ) + y * I) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact ContinuousAt.comp (g := Complex.Gamma) (f := fun y : ℝ => ((2 : ℝ) : ℂ) + y * I)
    hd.continuousAt (by fun_prop)

theorem norm_Gamma_two_line_le (y : ℝ) :
    ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ ≤ 48 * (1 + y ^ 2)⁻¹ := by
  have h := norm_Gamma_line_mul_le (c := 2) (by norm_num) le_rfl two_ne_zero y
  have hm : min |(2 : ℝ)| 1 * min (1 + 2) 1 = 1 := by norm_num
  rw [hm, div_one] at h
  have h1 : ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ ≤
      ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ * (1 + |y|) :=
    le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg y])
  linarith

theorem integrable_Gamma_line_two :
    Integrable (fun y : ℝ => Complex.Gamma (((2 : ℝ) : ℂ) + y * I)) :=
  (integrable_inv_one_add_sq.const_mul 48).mono' continuous_Gamma_line_two.aestronglyMeasurable
    (Eventually.of_forall norm_Gamma_two_line_le)

/-- 멜린 역변환: `u > 0` 에서 `e^{-u} = (1/2π) ∫ u^{-(2+iy)} Γ(2 + iy) dy`. -/
theorem exp_neg_eq_integral {u : ℝ} (hu : 0 < u) :
    ((Real.exp (-u) : ℝ) : ℂ) = (1 / (2 * Real.pi)) *
      ∫ y : ℝ, (u : ℂ) ^ (-(((2 : ℝ) : ℂ) + y * I)) * Complex.Gamma (((2 : ℝ) : ℂ) + y * I) := by
  have hvert : VerticalIntegrable (mellin (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ))) (2 : ℝ) := by
    unfold VerticalIntegrable
    refine integrable_Gamma_line_two.congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [mellin_exp_neg (by simp)]
  have hcont : ContinuousAt (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) u := by fun_prop
  have h := mellinInv_mellin_eq (2 : ℝ) _ hu mellinConvergent_exp_neg hvert hcont
  calc ((Real.exp (-u) : ℝ) : ℂ) = mellinInv 2 (mellin fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) u :=
        h.symm
    _ = _ := by
        rw [mellinInv, Complex.real_smul]
        congr 1
        · push_cast
          ring
        · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [smul_eq_mul]
          rw [mellin_exp_neg (by simp)]

/-- `Re w = 2` 위의 `n` 번째 항 `Γ(w) X^{w} μ(n) n^{-1-w}`. -/
noncomputable def mobiusLineTerm (X : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  Complex.Gamma (((2 : ℝ) : ℂ) + y * I) * (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) *
    LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ)) (1 + (((2 : ℝ) : ℂ) + y * I)) n

theorem mobius_term_pointwise {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) (w : ℂ) :
    (μ n : ℂ) / n * ((((n : ℝ) / X : ℝ) : ℂ) ^ (-w) * Complex.Gamma w) =
      Complex.Gamma w * (X : ℂ) ^ w * LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ)) (1 + w) n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnw : (n : ℂ) ^ w ≠ 0 := fun h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  simp only [LSeries.term_def, hn, ↓reduceIte]
  have h1 : (((n : ℝ) / X : ℝ) : ℂ) ^ (-w) = (X : ℂ) ^ w / (n : ℂ) ^ w := by
    have hc : (((n : ℝ) / X : ℝ) : ℂ) = ((n : ℝ) : ℂ) / (X : ℂ) := by push_cast; ring
    rw [hc, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hX.le, Complex.cpow_neg,
      Complex.cpow_neg, Complex.ofReal_natCast, inv_div_inv]
  have h2 : (n : ℂ) ^ (1 + w) = (n : ℂ) * (n : ℂ) ^ w := by
    rw [Complex.cpow_add _ _ hn', Complex.cpow_one]
  rw [h1, h2]
  field_simp

theorem mobius_term_eq_integral {X : ℝ} (hX : 0 < X) (n : ℕ) :
    (if n = 0 then (0 : ℂ) else (μ n : ℂ) / n * Complex.exp (-(n : ℂ) / X)) =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, mobiusLineTerm X n y := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mobiusLineTerm, LSeries.term]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : 0 < (n : ℝ) / X := div_pos hn0 hX
  have hexp : Complex.exp (-(n : ℂ) / X) = ((Real.exp (-((n : ℝ) / X)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  simp only [hn, ↓reduceIte]
  rw [hexp, exp_neg_eq_integral hu]
  calc (μ n : ℂ) / n * ((1 / (2 * Real.pi)) * ∫ y : ℝ, (((n : ℝ) / X : ℝ) : ℂ) ^
        (-(((2 : ℝ) : ℂ) + y * I)) * Complex.Gamma (((2 : ℝ) : ℂ) + y * I))
      = (1 / (2 * Real.pi)) * ((μ n : ℂ) / n * ∫ y : ℝ, (((n : ℝ) / X : ℝ) : ℂ) ^
        (-(((2 : ℝ) : ℂ) + y * I)) * Complex.Gamma (((2 : ℝ) : ℂ) + y * I)) := by ring
    _ = (1 / (2 * Real.pi)) * ∫ y : ℝ, mobiusLineTerm X n y := by
        rw [← integral_const_mul]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact mobius_term_pointwise hX hn _

theorem continuous_term_line (f : ℕ → ℂ) (n : ℕ) (c : ℂ) :
    Continuous (fun y : ℝ => LSeries.term f (c + y * I) n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_def, ↓reduceIte]
    exact continuous_const
  · simp only [LSeries.term_def, hn, ↓reduceIte]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hc : Continuous fun y : ℝ => c + y * I := by fun_prop
    exact continuous_const.div (hc.const_cpow (Or.inl hn'))
      (fun y h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1)

theorem norm_mobiusLineTerm {X : ℝ} (hX : 0 < X) (n : ℕ) (y : ℝ) :
    ‖mobiusLineTerm X n y‖ = X ^ (2 : ℝ) * ‖LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ)) 3 n‖ *
      ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ := by
  have hre1 : (1 + (((2 : ℝ) : ℂ) + y * I)).re = (3 : ℂ).re := by norm_num
  have hre2 : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
  rw [mobiusLineTerm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, hre2,
    LSeries.norm_term_eq, LSeries.norm_term_eq, hre1]
  ring

theorem continuous_mobiusLineTerm {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Continuous (mobiusLineTerm X n) := by
  have h1 := continuous_Gamma_line_two
  have h2 : Continuous fun y : ℝ => (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) :=
    (by fun_prop : Continuous fun y : ℝ => ((2 : ℝ) : ℂ) + y * I).const_cpow
      (Or.inl (by exact_mod_cast hX.ne'))
  have h3 := continuous_term_line (fun n : ℕ => ((μ n : ℤ) : ℂ)) n (1 + ((2 : ℝ) : ℂ))
  have h3' : Continuous fun y : ℝ =>
      LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ)) (1 + (((2 : ℝ) : ℂ) + y * I)) n := by
    refine h3.congr fun y => ?_
    rw [add_assoc]
  exact (h1.mul h2).mul h3'

theorem integrable_mobiusLineTerm {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Integrable (mobiusLineTerm X n) := by
  refine (integrable_Gamma_line_two.norm.const_mul
    (X ^ (2 : ℝ) * ‖LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ)) 3 n‖)).mono'
    (continuous_mobiusLineTerm hX n).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mobiusLineTerm hX n y]

theorem summable_integral_norm_mobiusLineTerm {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ => ∫ y : ℝ, ‖mobiusLineTerm X n y‖ := by
  have hS : Summable fun n : ℕ => ‖LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ)) 3 n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num))
  refine (hS.mul_left (X ^ (2 : ℝ) * ∫ y : ℝ, ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖)).congr
    (fun n => ?_)
  simp_rw [norm_mobiusLineTerm hX n]
  rw [integral_const_mul]
  ring

/-- `Re (1 + w) = 3` 에서 `∑ μ(n) n^{-1-w} = ζ(1+w)⁻¹`. -/
theorem tsum_mobiusLineTerm {X : ℝ} (y : ℝ) :
    ∑' n : ℕ, mobiusLineTerm X n y =
      Complex.Gamma (((2 : ℝ) : ℂ) + y * I) * (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) /
        riemannZeta (1 + (((2 : ℝ) : ℂ) + y * I)) := by
  simp only [mobiusLineTerm]
  rw [tsum_mul_left]
  have hre : 1 < (1 + (((2 : ℝ) : ℂ) + y * I)).re := by norm_num
  have hL : LSeries (fun n : ℕ => ((μ n : ℤ) : ℂ)) (1 + (((2 : ℝ) : ℂ) + y * I)) =
      (riemannZeta (1 + (((2 : ℝ) : ℂ) + y * I)))⁻¹ := by
    have h := LSeries_one_mul_Lseries_moebius hre
    rw [LSeries_one_eq_riemannZeta hre] at h
    exact eq_inv_of_mul_eq_one_right h
  rw [show (∑' n : ℕ, LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ))
      (1 + (((2 : ℝ) : ℂ) + y * I)) n) = LSeries (fun n : ℕ => ((μ n : ℤ) : ℂ))
      (1 + (((2 : ℝ) : ℂ) + y * I)) from rfl, hL, div_eq_mul_inv]

/-- **`Re w = 2` 위의 멜린 항등식.** `X ≥ 1` 에서
`∑_{n ≥ 1} μ(n)/n · e^{-n/X} = (1/2π) ∫ Γ(2 + it) X^{2+it} / ζ(3 + it) dt`. -/
theorem smooth_mobius_mellin_identity (X : ℝ) (hX : 1 ≤ X) :
    (∑' n : ℕ, if n = 0 then (0 : ℂ) else (μ n : ℂ) / n * Complex.exp (-(n : ℂ) / X)) =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, Complex.Gamma (2 + t * I) * (X : ℂ) ^ (2 + t * I) /
          riemannZeta (1 + (2 + t * I)) := by
  have hX0 : 0 < X := by linarith
  have key : (∑' n : ℕ, if n = 0 then (0 : ℂ) else (μ n : ℂ) / n * Complex.exp (-(n : ℂ) / X)) =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, Complex.Gamma (((2 : ℝ) : ℂ) + y * I) *
        (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) / riemannZeta (1 + (((2 : ℝ) : ℂ) + y * I)) := by
    calc (∑' n : ℕ, if n = 0 then (0 : ℂ) else (μ n : ℂ) / n * Complex.exp (-(n : ℂ) / X))
        = ∑' n : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, mobiusLineTerm X n y :=
          tsum_congr (mobius_term_eq_integral hX0)
      _ = (1 / (2 * (Real.pi : ℂ))) * ∑' n : ℕ, ∫ y : ℝ, mobiusLineTerm X n y := tsum_mul_left
      _ = (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, ∑' n : ℕ, mobiusLineTerm X n y := by
          rw [integral_tsum_of_summable_integral_norm (integrable_mobiusLineTerm hX0)
            (summable_integral_norm_mobiusLineTerm hX0)]
      _ = _ := by simp_rw [tsum_mobiusLineTerm]
  rw [key]
  norm_num

/-! ## 2. `w = 0` 의 제거 가능 특이점 -/

/-- `F_X(w) = Γ(w) X^w / ζ(1+w)`. -/
noncomputable def mobiusKernel (X : ℝ) (w : ℂ) : ℂ :=
  Complex.Gamma w * (X : ℂ) ^ w / riemannZeta (1 + w)

theorem norm_mobiusKernel {X : ℝ} (hX : 0 < X) (w : ℂ) :
    ‖mobiusKernel X w‖ = ‖Complex.Gamma w‖ * X ^ w.re * ‖(riemannZeta (1 + w))⁻¹‖ := by
  rw [mobiusKernel, div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]

theorem differentiableAt_mobiusKernel {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : -1 < w.re)
    (hw0 : w ≠ 0) (hζ0 : riemannZeta (1 + w) ≠ 0) :
    DifferentiableAt ℂ (mobiusKernel X) w := by
  have hΓ : DifferentiableAt ℂ Complex.Gamma w := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    rcases m with _ | m
    · apply hw0
      simpa using hm
    · have h := congrArg Complex.re hm
      simp at h
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have h1 : (1 + w) ≠ 1 := by
    intro h
    apply hw0
    linear_combination h
  have hζ : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (1 + w)) w :=
    (differentiableAt_riemannZeta h1).comp w ((differentiableAt_const 1).add differentiableAt_id)
  have hcp : DifferentiableAt ℂ (fun w : ℂ => (X : ℂ) ^ w) w :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hX.ne'))
  exact (hΓ.mul hcp).div hζ hζ0

theorem tendsto_mul_Gamma_zero :
    Tendsto (fun w : ℂ => w * Complex.Gamma w) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto (fun w : ℂ => w + 1) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun w : ℂ => w + 1 := by fun_prop
    simpa using hc.tendsto 0
  have h2 : Tendsto (fun w : ℂ => Complex.Gamma (w + 1)) (𝓝 0) (𝓝 1) := by
    have := Complex.differentiableAt_Gamma_one.continuousAt.tendsto.comp h1
    rwa [Complex.Gamma_one] at this
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact Complex.Gamma_add_one w hw

theorem tendsto_mul_riemannZeta_one_add :
    Tendsto (fun w : ℂ => w * riemannZeta (1 + w)) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto (fun w : ℂ => 1 + w) (𝓝[≠] 0) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((continuous_const_add (1 : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      have hw' : w ≠ 0 := hw
      apply hw'
      have h' : 1 + w = 1 := h
      linear_combination h'
  refine (riemannZeta_residue_one.comp h1).congr' (Eventually.of_forall fun w => ?_)
  simp

/-- **`w = 0` 의 제거 가능 특이점.** `w ≠ 0 → 0` 에서 `Γ(w)/ζ(1+w) = (wΓ(w))/(wζ(1+w)) → 1`. -/
theorem gamma_div_zeta_removable_at_zero :
    Tendsto (fun w : ℂ => Complex.Gamma w / riemannZeta (1 + w)) (𝓝[≠] 0) (𝓝 1) := by
  have h := tendsto_mul_Gamma_zero.div tendsto_mul_riemannZeta_one_add one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Pi.div_apply]
  exact mul_div_mul_left _ _ hw

theorem tendsto_mobiusKernel_zero {X : ℝ} (hX : 0 < X) :
    Tendsto (mobiusKernel X) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Tendsto (fun w : ℂ => (X : ℂ) ^ w) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun w : ℂ => (X : ℂ) ^ w) :=
      continuous_id.const_cpow (Or.inl (by exact_mod_cast hX.ne'))
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := gamma_div_zeta_removable_at_zero.mul hc
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun w => ?_)
  simp only [mobiusKernel]
  ring

/-! ## 세로선 위의 `ζ⁻¹` 상계와 적분 가능성 -/

theorem inv_zeta_le_mul_abs_im (hRH : RiemannHypothesis) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) :
    ∃ B > 0, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 3 → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ B * |s.im| := by
  obtain ⟨C, hC, hCb⟩ := inv_zeta_growth_of_rh hRH δ 1 hδ hδ' one_pos
  obtain ⟨C₂, hC₂, hC₂b⟩ := inv_zeta_bounded_right_of_one 1 one_pos
  refine ⟨C + C₂, by positivity, fun s h1 h2 h3 => ?_⟩
  have habs : 0 ≤ |s.im| := abs_nonneg _
  rcases le_or_gt s.re 2 with h | h
  · have hb := hCb s h1 h h3
    rw [Real.rpow_one] at hb
    calc ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| := hb
      _ ≤ (C + C₂) * |s.im| := by nlinarith
  · have hb := hC₂b s (by linarith)
    calc ‖(riemannZeta s)⁻¹‖ ≤ C₂ := hb
      _ ≤ C₂ * |s.im| := by nlinarith
      _ ≤ (C + C₂) * |s.im| := by nlinarith

theorem exists_bound_inv_zeta_segment (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ)
    (hσ1 : σ < 1) : ∃ B, ∀ y : ℝ, |y| ≤ 2 → ‖(riemannZeta (σ + y * I))⁻¹‖ ≤ B := by
  have hcont : Continuous (fun y : ℝ => (riemannZeta (σ + y * I))⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hne : (σ : ℂ) + y * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hz : riemannZeta (σ + y * I) ≠ 0 :=
      riemannZeta_ne_zero_of_rh hRH (by simp; linarith) hne
    have h1 : ContinuousAt riemannZeta (σ + y * I) :=
      (differentiableAt_riemannZeta hne).continuousAt
    have h2 : ContinuousAt (fun y : ℝ => (σ : ℂ) + y * I) y := by fun_prop
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + y * I) h1 h2).inv₀ hz
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨B, fun y hy => hB y (abs_le.mp hy)⟩

/-- 리만 가설 아래 `Re s = 1/2 + δ` 위에서 `‖ζ(s)⁻¹‖ ≤ B (1 + |Im s|)`. -/
theorem exists_inv_zeta_line_bound (hRH : RiemannHypothesis) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) :
    ∃ B > 0, ∀ y : ℝ, ‖(riemannZeta ((1 / 2 + δ : ℝ) + y * I))⁻¹‖ ≤ B * (1 + |y|) := by
  obtain ⟨B₁, hB₁, hB₁b⟩ := inv_zeta_le_mul_abs_im hRH δ hδ hδ'.le
  obtain ⟨B₀, hB₀⟩ := exists_bound_inv_zeta_segment hRH (σ := 1 / 2 + δ) (by linarith)
    (by linarith)
  refine ⟨B₁ + |B₀| + 1, by positivity, fun y => ?_⟩
  have hy0 : 0 ≤ |y| := abs_nonneg y
  rcases le_or_gt |y| 2 with hy | hy
  · calc ‖(riemannZeta ((1 / 2 + δ : ℝ) + y * I))⁻¹‖ ≤ B₀ := hB₀ y hy
      _ ≤ |B₀| := le_abs_self _
      _ ≤ (B₁ + |B₀| + 1) * 1 := by linarith
      _ ≤ (B₁ + |B₀| + 1) * (1 + |y|) := by gcongr; linarith
  · have hre : (((1 / 2 + δ : ℝ) : ℂ) + y * I).re = 1 / 2 + δ := by simp
    have him : (((1 / 2 + δ : ℝ) : ℂ) + y * I).im = y := by simp
    have hb := hB₁b (((1 / 2 + δ : ℝ) : ℂ) + y * I) (by rw [hre]) (by rw [hre]; linarith)
      (by rw [him]; linarith)
    rw [him] at hb
    calc ‖(riemannZeta ((1 / 2 + δ : ℝ) + y * I))⁻¹‖ ≤ B₁ * |y| := hb
      _ ≤ (B₁ + |B₀| + 1) * (1 + |y|) := by nlinarith [abs_nonneg B₀]

theorem norm_mobiusKernel_line_le {X : ℝ} (hX : 0 < X) {c B : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 2)
    (hc0 : c ≠ 0) (hB : ∀ y : ℝ, ‖(riemannZeta (1 + (c + y * I)))⁻¹‖ ≤ B * (1 + |y|))
    (y : ℝ) :
    ‖mobiusKernel X (c + y * I)‖ ≤
      X ^ c * B * (48 / (min |c| 1 * min (1 + c) 1)) * (1 + y ^ 2)⁻¹ := by
  have hB0 : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hB 0)
    simpa using h
  have hre : ((c : ℂ) + y * I).re = c := by simp
  rw [norm_mobiusKernel hX, hre]
  have hG := norm_Gamma_line_mul_le hc1 hc2 hc0 y
  have hXc : 0 ≤ X ^ c := Real.rpow_nonneg hX.le c
  calc ‖Complex.Gamma (c + y * I)‖ * X ^ c * ‖(riemannZeta (1 + (c + y * I)))⁻¹‖
      ≤ ‖Complex.Gamma (c + y * I)‖ * X ^ c * (B * (1 + |y|)) :=
        mul_le_mul_of_nonneg_left (hB y) (by positivity)
    _ = X ^ c * B * (‖Complex.Gamma (c + y * I)‖ * (1 + |y|)) := by ring
    _ ≤ X ^ c * B * (48 / (min |c| 1 * min (1 + c) 1) * (1 + y ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = X ^ c * B * (48 / (min |c| 1 * min (1 + c) 1)) * (1 + y ^ 2)⁻¹ := by ring

theorem integrable_mobiusKernel_line {X : ℝ} (hX : 0 < X) {c B : ℝ} (hc1 : -1 < c)
    (hc2 : c ≤ 2) (hc0 : c ≠ 0)
    (hB : ∀ y : ℝ, ‖(riemannZeta (1 + (c + y * I)))⁻¹‖ ≤ B * (1 + |y|))
    (hζ : ∀ y : ℝ, riemannZeta (1 + (c + y * I)) ≠ 0) :
    Integrable (fun y : ℝ => mobiusKernel X (c + y * I)) := by
  have hcont : Continuous (fun y : ℝ => mobiusKernel X (c + y * I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hw : -1 < ((c : ℂ) + y * I).re := by simp; linarith
    have hw0 : (c : ℂ) + y * I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      exact hc0 this
    exact ContinuousAt.comp (g := mobiusKernel X) (f := fun y : ℝ => (c : ℂ) + y * I)
      (differentiableAt_mobiusKernel hX hw hw0 (hζ y)).continuousAt (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul
    (X ^ c * B * (48 / (min |c| 1 * min (1 + c) 1)))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  exact norm_mobiusKernel_line_le hX hc1 hc2 hc0 hB y

/-! ## 3. 직사각형 등고선 이동 -/

/-- 리만 가설 아래 가로변 `c ≤ x ≤ 2`, `|σ| = T ≥ 2` 에서 `‖F_X(x + iσ)‖ ≤ K/T²`. -/
theorem norm_mobiusKernel_horizontal_le (hRH : RiemannHypothesis) (δ : ℝ) (hδ : 0 < δ)
    (hδ_half : δ < 1 / 2) {X : ℝ} (hX : 1 ≤ X) :
    ∃ K : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ x : ℝ, -1 / 2 + δ ≤ x → x ≤ 2 → ∀ σ : ℝ, |σ| = T →
      ‖mobiusKernel X (x + σ * I)‖ ≤ K / T ^ 2 := by
  have hX0 : 0 < X := by linarith
  obtain ⟨B₁, hB₁, hB₁b⟩ := inv_zeta_le_mul_abs_im hRH δ hδ hδ_half.le
  refine ⟨24 * X ^ (2 : ℝ) * B₁, fun T hT x hx1 hx2 σ hσ => ?_⟩
  have hre : ((x : ℂ) + σ * I).re = x := by simp
  have him : ((x : ℂ) + σ * I).im = σ := by simp
  rw [norm_mobiusKernel hX0, hre]
  have hG := norm_Gamma_mul_abs_im_pow_le (w := (x : ℂ) + σ * I) (by rw [hre]; linarith)
    (by rw [hre]; exact hx2)
  rw [him, hσ] at hG
  have hre1 : (1 + ((x : ℂ) + σ * I)).re = 1 + x := by simp
  have him1 : (1 + ((x : ℂ) + σ * I)).im = σ := by simp
  have hζ := hB₁b (1 + ((x : ℂ) + σ * I)) (by rw [hre1]; linarith) (by rw [hre1]; linarith)
    (by rw [him1, hσ]; exact hT)
  rw [him1, hσ] at hζ
  have hXx : X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hx2
  have hT0 : 0 < T := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc ‖Complex.Gamma ((x : ℂ) + σ * I)‖ * X ^ x * ‖(riemannZeta (1 + ((x : ℂ) + σ * I)))⁻¹‖ *
        T ^ 2
      ≤ ‖Complex.Gamma ((x : ℂ) + σ * I)‖ * X ^ (2 : ℝ) * (B₁ * T) * T ^ 2 := by gcongr
    _ = X ^ (2 : ℝ) * B₁ * (‖Complex.Gamma ((x : ℂ) + σ * I)‖ * T ^ 3) := by ring
    _ ≤ X ^ (2 : ℝ) * B₁ * 24 := by gcongr
    _ = 24 * X ^ (2 : ℝ) * B₁ := by ring

theorem integrable_mobiusKernel_two {X : ℝ} (hX : 0 < X) :
    Integrable (fun y : ℝ => mobiusKernel X (((2 : ℝ) : ℂ) + y * I)) := by
  obtain ⟨C₃, hC₃, hC₃b⟩ := inv_zeta_bounded_right_of_one 2 two_pos
  refine integrable_mobiusKernel_line hX (B := C₃) (by norm_num) le_rfl two_ne_zero
    (fun y => ?_) (fun y => ?_)
  · have hre : (3 : ℝ) ≤ (1 + (((2 : ℝ) : ℂ) + y * I)).re := by norm_num
    calc ‖(riemannZeta (1 + (((2 : ℝ) : ℂ) + y * I)))⁻¹‖ ≤ C₃ := hC₃b _ (by linarith)
      _ ≤ C₃ * (1 + |y|) := le_mul_of_one_le_right hC₃.le (by linarith [abs_nonneg y])
  · exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)

theorem integrable_mobiusKernel_left (hRH : RiemannHypothesis) (δ : ℝ) (hδ : 0 < δ)
    (hδ_half : δ < 1 / 2) {X : ℝ} (hX : 0 < X) :
    Integrable (fun y : ℝ => mobiusKernel X (((-1 / 2 + δ : ℝ) : ℂ) + y * I)) := by
  obtain ⟨B, hB, hBb⟩ := exists_inv_zeta_line_bound hRH δ hδ hδ_half
  have hshift : ∀ y : ℝ, (1 + (((-1 / 2 + δ : ℝ) : ℂ) + y * I)) = ((1 / 2 + δ : ℝ) : ℂ) + y * I := by
    intro y
    push_cast
    ring
  refine integrable_mobiusKernel_line hX (B := B) (by linarith) (by linarith) (by linarith)
    (fun y => ?_) (fun y => ?_)
  · rw [hshift]
    exact hBb y
  · rw [hshift]
    have hne : ((1 / 2 + δ : ℝ) : ℂ) + y * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact riemannZeta_ne_zero_of_rh hRH (by simp; linarith) hne

/-- `F_X` 를 `w = 0` 에서 값 `1` 로 이은 함수에 대한 직사각형 `[c, 2] × [-T, T]` 위의 코시 정리. -/
theorem rect_mobiusKernel_eq_zero (hRH : RiemannHypothesis) (δ : ℝ) (hδ : 0 < δ)
    (hδ_half : δ < 1 / 2) {X : ℝ} (hX : 0 < X) {T : ℝ} (hT : 0 < T) :
    (∫ x : ℝ in (-1 / 2 + δ)..2, mobiusKernel X (x + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-1 / 2 + δ)..2, mobiusKernel X (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, mobiusKernel X (((2 : ℝ) : ℂ) + y * I)) -
      I • (∫ y : ℝ in (-T)..T, mobiusKernel X (((-1 / 2 + δ : ℝ) : ℂ) + y * I)) = 0 := by
  set c : ℝ := -1 / 2 + δ with hc
  set F := mobiusKernel X with hF
  set Fu : ℂ → ℂ := Function.update F 0 1 with hFu
  have hFu_eq : ∀ w : ℂ, w ≠ 0 → Fu w = F w := fun w hw => Function.update_of_ne hw _ _
  have hFu_ev : ∀ w : ℂ, w ≠ 0 → Fu =ᶠ[𝓝 w] F := fun w hw =>
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw) fun v hv => hFu_eq v hv
  have hdiff : ∀ w : ℂ, c ≤ w.re → w ≠ 0 → DifferentiableAt ℂ F w := by
    intro w hw hw0
    have hne : 1 + w ≠ 1 := by
      intro h
      apply hw0
      linear_combination h
    exact differentiableAt_mobiusKernel hX (by linarith) hw0
      (riemannZeta_ne_zero_of_rh hRH (by simp; linarith) hne)
  have hc2 : c ≤ 2 := by linarith
  have Hc : ContinuousOn Fu ([[c, 2]] ×ℂ [[-T, T]]) := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_ne w 0 with rfl | hw0
    · exact continuousAt_update_same.mpr (tendsto_mobiusKernel_zero hX)
    · have hre : c ≤ w.re := by
        have h1 : w.re ∈ [[c, 2]] := hw.1
        rw [Set.uIcc_of_le hc2] at h1
        exact h1.1
      exact (hdiff w hre hw0).continuousAt.congr (hFu_ev w hw0).symm
  have Hd : ∀ w ∈ Ioo (min c 2) (max c 2) ×ℂ Ioo (min (-T) T) (max (-T) T) \ {0},
      DifferentiableAt ℂ Fu w := by
    intro w hw
    have hw0 : w ≠ 0 := hw.2
    have hre : c ≤ w.re := by
      have h1 : w.re ∈ Ioo (min c 2) (max c 2) := hw.1.1
      rw [min_eq_left hc2] at h1
      exact h1.1.le
    exact (hdiff w hre hw0).congr_of_eventuallyEq (hFu_ev w hw0)
  have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Fu
    (⟨c, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) {0} (Set.countable_singleton 0) Hc Hd
  have h' : (∫ x : ℝ in c..2, Fu (x + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in c..2, Fu (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, Fu (((2 : ℝ) : ℂ) + y * I)) -
      I • (∫ y : ℝ in (-T)..T, Fu ((c : ℂ) + y * I)) = 0 := h
  have e1 : (∫ x : ℝ in c..2, Fu (x + ((-T : ℝ) : ℂ) * I)) =
      ∫ x : ℝ in c..2, F (x + ((-T : ℝ) : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hFu_eq _ (by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith)
  have e2 : (∫ x : ℝ in c..2, Fu (x + (T : ℂ) * I)) = ∫ x : ℝ in c..2, F (x + (T : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hFu_eq _ (by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith)
  have e3 : (∫ y : ℝ in (-T)..T, Fu (((2 : ℝ) : ℂ) + y * I)) =
      ∫ y : ℝ in (-T)..T, F (((2 : ℝ) : ℂ) + y * I) :=
    intervalIntegral.integral_congr fun y _ => hFu_eq _ (by
      intro h0
      have := congrArg Complex.re h0
      simp at this)
  have e4 : (∫ y : ℝ in (-T)..T, Fu ((c : ℂ) + y * I)) = ∫ y : ℝ in (-T)..T, F ((c : ℂ) + y * I) :=
    intervalIntegral.integral_congr fun y _ => hFu_eq _ (by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith)
  rw [e1, e2, e3, e4] at h'
  exact h'

/-- 직사각형 `[c, 2] × [-T, T]` 위의 코시 정리와 가로변의 `T^{-2}` 상계로
`∫ F_X(2 + iy) dy = ∫ F_X(c + iy) dy`, `c = -1/2 + δ`. -/
theorem integral_mobiusKernel_shift (hRH : RiemannHypothesis) (δ : ℝ) (hδ : 0 < δ)
    (hδ_half : δ < 1 / 2) {X : ℝ} (hX : 1 ≤ X) :
    ∫ y : ℝ, mobiusKernel X (((2 : ℝ) : ℂ) + y * I) =
      ∫ y : ℝ, mobiusKernel X (((-1 / 2 + δ : ℝ) : ℂ) + y * I) := by
  have hX0 : 0 < X := by linarith
  set c : ℝ := -1 / 2 + δ with hc
  set F := mobiusKernel X with hF
  obtain ⟨K, hK⟩ := norm_mobiusKernel_horizontal_le hRH δ hδ hδ_half hX
  have hlim0 : Tendsto (fun T : ℝ => K / T ^ 2 * |2 - c|) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K)).div_atTop (tendsto_pow_atTop (two_ne_zero))
    simpa using h.mul_const |2 - c|
  have hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in c..2, F (x + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop 2] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by linarith)] at hx'
    exact hK T hT x hx'.1 hx'.2 (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
  have htop : Tendsto (fun T : ℝ => ∫ x : ℝ in c..2, F (x + (T : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop 2] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by linarith)] at hx'
    exact hK T hT x hx'.1 hx'.2 T (abs_of_pos (by linarith))
  have hr : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, F (((2 : ℝ) : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, F (((2 : ℝ) : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral (integrable_mobiusKernel_two hX0) tendsto_neg_atTop_atBot
      tendsto_id
  have hl : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, F ((c : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, F ((c : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral (integrable_mobiusKernel_left hRH δ hδ hδ_half hX0)
      tendsto_neg_atTop_atBot tendsto_id
  have hΦ := ((hbot.sub htop).add (hr.const_smul I)).sub (hl.const_smul I)
  have hΦ0 : Tendsto (fun T : ℝ => (∫ x : ℝ in c..2, F (x + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in c..2, F (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, F (((2 : ℝ) : ℂ) + y * I)) -
      I • (∫ y : ℝ in (-T)..T, F ((c : ℂ) + y * I))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (rect_mobiusKernel_eq_zero hRH δ hδ hδ_half hX0 hT).symm
  have heq := tendsto_nhds_unique hΦ hΦ0
  have hI : I • ((∫ y : ℝ, F (((2 : ℝ) : ℂ) + y * I)) - ∫ y : ℝ, F ((c : ℂ) + y * I)) = 0 := by
    rw [smul_sub]
    simpa using heq
  rw [smul_eq_mul, mul_eq_zero] at hI
  rcases hI with h | h
  · exact absurd h Complex.I_ne_zero
  · exact sub_eq_zero.mp h

/-- **등고선 이동.** 리만 가설 아래 `0 < δ < 1/2`, `X ≥ 2` 에서
`∑_{n ≥ 1} μ(n)/n · e^{-n/X} = (1/2π) ∫ Γ(c + it) X^{c+it} / ζ(1 + c + it) dt`, `c = -1/2 + δ`. -/
theorem smooth_mobius_contour_shift (hRH : RiemannHypothesis) (δ : ℝ)
    (hδ : 0 < δ) (hδ_half : δ < 1 / 2) (X : ℝ) (hX : 2 ≤ X) :
    (∑' n : ℕ, if n = 0 then (0 : ℂ) else (μ n : ℂ) / n * Complex.exp (-(n : ℂ) / X)) =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, Complex.Gamma ((-1 / 2 + δ) + t * I) * (X : ℂ) ^ ((-1 / 2 + δ) + t * I) /
          riemannZeta (1 + ((-1 / 2 + δ) + t * I)) := by
  rw [smooth_mobius_mellin_identity X (by linarith)]
  have h := integral_mobiusKernel_shift hRH δ hδ hδ_half (X := X) (by linarith)
  have e1 : ∀ t : ℝ, ((2 : ℝ) : ℂ) + t * I = 2 + t * I := fun t => by norm_num
  have e2 : ∀ t : ℝ, ((-1 / 2 + δ : ℝ) : ℂ) + t * I = (-1 / 2 + δ) + t * I := fun t => by
    push_cast
    ring
  simp only [mobiusKernel, e1, e2] at h
  rw [h]

/-! ## 4. 리만 가설 아래 매끈한 뫼비우스 합의 상계 -/

/-- **매끈한 뫼비우스 합의 상계.** 리만 가설 아래 `0 < δ < 1/2` 이면
`‖∑_{n ≥ 1} μ(n)/n · e^{-n/X}‖ ≤ C X^{-1/2+δ}` (`X ≥ 2`). -/
theorem smooth_mobius_bound_of_rh (hRH : RiemannHypothesis) (δ : ℝ)
    (hδ : 0 < δ) (hδ_half : δ < 1 / 2) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else (μ n : ℂ) / n * Complex.exp (-(n : ℂ) / X)‖ ≤
        C * X ^ (-1 / 2 + δ) := by
  set H : ℝ → ℝ := fun y => ‖Complex.Gamma (((-1 / 2 + δ : ℝ) : ℂ) + y * I)‖ *
    ‖(riemannZeta (1 + (((-1 / 2 + δ : ℝ) : ℂ) + y * I)))⁻¹‖ with hH
  have hH0 : 0 ≤ ∫ y : ℝ, H y := integral_nonneg fun y => by positivity
  have hπ : 0 < 1 / (2 * Real.pi) := by positivity
  refine ⟨1 / (2 * Real.pi) * (∫ y : ℝ, H y) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hπ.le hH0) one_pos, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hsum : (∑' n : ℕ, if n = 0 then (0 : ℂ) else (μ n : ℂ) / n * Complex.exp (-(n : ℂ) / X)) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, mobiusKernel X (((-1 / 2 + δ : ℝ) : ℂ) + y * I) := by
    rw [smooth_mobius_mellin_identity X (by linarith),
      ← integral_mobiusKernel_shift hRH δ hδ hδ_half (X := X) (by linarith)]
    have e1 : ∀ t : ℝ, ((2 : ℝ) : ℂ) + t * I = 2 + t * I := fun t => by norm_num
    simp only [mobiusKernel, e1]
  have hnorm : ∀ y : ℝ, ‖mobiusKernel X (((-1 / 2 + δ : ℝ) : ℂ) + y * I)‖ =
      X ^ (-1 / 2 + δ) * H y := by
    intro y
    have hre : (((-1 / 2 + δ : ℝ) : ℂ) + y * I).re = -1 / 2 + δ := by simp
    rw [norm_mobiusKernel hX0, hre, hH]
    ring
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    have : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hπ.le]
  have hXpos : 0 < X ^ (-1 / 2 + δ) := Real.rpow_pos_of_pos hX0 _
  rw [hsum, norm_mul, hcoef]
  calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, mobiusKernel X (((-1 / 2 + δ : ℝ) : ℂ) + y * I)‖
      ≤ 1 / (2 * Real.pi) * ∫ y : ℝ, ‖mobiusKernel X (((-1 / 2 + δ : ℝ) : ℂ) + y * I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hπ.le
    _ = 1 / (2 * Real.pi) * (X ^ (-1 / 2 + δ) * ∫ y : ℝ, H y) := by
        rw [integral_congr_ae (Eventually.of_forall hnorm), integral_const_mul]
    _ ≤ (1 / (2 * Real.pi) * (∫ y : ℝ, H y) + 1) * X ^ (-1 / 2 + δ) := by
        have e : 1 / (2 * Real.pi) * (X ^ (-1 / 2 + δ) * ∫ y : ℝ, H y) + X ^ (-1 / 2 + δ) =
            (1 / (2 * Real.pi) * (∫ y : ℝ, H y) + 1) * X ^ (-1 / 2 + δ) := by ring
        linarith

end Gear.PD.Ch2.RH.MobiusSum

/-! ## 쓰인 공리 -/

