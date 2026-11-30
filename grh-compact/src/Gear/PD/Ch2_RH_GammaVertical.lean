-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_MobiusSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Hadamard

/-!
# 제2장: 세로선 위의 감마 함수

이름공간은 `Gear.PD.Ch2.RH.GammaVertical` 이다.

* `norm_Gamma_half_sq`: `‖Γ(1/2 + iy)‖² = π / cosh(πy)` (반사 공식과 켤레 대칭).
* `norm_Gamma_le_upper_half`: `1/2 ≤ x ≤ 3/2` 에서 `‖Γ(x+iy)‖ ≤ 6e (1+|y|)^{x-1/2} e^{-π|y|/2}`
  (`Γ(z) e^{-iπz/2} e^{(z-z₀)²}` 에 대한 아다마르 세 직선 정리).
* `norm_Gamma_le_upper`: `1/8 ≤ x ≤ 3/2` 에서 `‖Γ(x+iy)‖ ≤ 54e (1+|y|)^{x-1/2} e^{-π|y|/2}`
  (`Γ(z) = Γ(z+1)/z`).
* `norm_Gamma_ge_lower`: `1/8 ≤ x ≤ 7/8` 에서 `‖Γ(x+iy)‖ ≥ (π/54e) (1+|y|)^{x-1/2} e^{-π|y|/2}`
  (`Γ(z)Γ(1-z) = π/sin(πz)`, `‖sin(πz)‖ ≤ e^{π|y|}`).
* `norm_Gamma_ratio_le`: 허수부가 같은 `w₁, w₂` (`1/8 ≤ Re w₁ ≤ 3/2`, `1/8 ≤ Re w₂ ≤ 7/8`) 에서
  `‖Γ(w₁)‖ ≤ (54e)²/π · (1+|Im w₁|)^{Re w₁ - Re w₂} ‖Γ(w₂)‖`.
-/

section

namespace Gear.PD.Ch2.RH.GammaVertical

open Gear.PD.Ch2.RH.MobiusSum
open Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate

theorem norm_Gamma_half_sq (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + y * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + y * I)
  have hc : (1 : ℂ) - (1 / 2 + y * I) = conj (1 / 2 + y * I) := by
    apply Complex.ext <;> simp; norm_num
  rw [hc, Complex.Gamma_conj, Complex.mul_conj] at h
  have hsin : Complex.sin (Real.pi * (1 / 2 + y * I)) = ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    have e : (Real.pi : ℂ) * (1 / 2 + y * I) = (Real.pi / 2 : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I,
      Complex.ofReal_cosh]
    ring
  rw [hsin] at h
  rw [Complex.sq_norm]
  have h' : ((Complex.normSq (Complex.Gamma (1 / 2 + y * I)) : ℝ) : ℂ) =
      ((Real.pi / Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

theorem norm_Gamma_half_le (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + y * I)‖ ≤ 3 * Real.exp (-(Real.pi * |y|) / 2) := by
  have h := norm_Gamma_half_sq y
  have hcosh : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
    rw [Real.cosh_eq]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      have := Real.exp_pos (-(Real.pi * y))
      linarith
    · rw [abs_of_nonpos hy, show Real.pi * -y = -(Real.pi * y) by ring]
      have := Real.exp_pos (Real.pi * y)
      linarith
  have hpos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have hE : Real.exp (-(Real.pi * |y|)) * Real.exp (Real.pi * |y|) = 1 := by
    rw [← Real.exp_add]
    simp
  have hsq : ‖Complex.Gamma (1 / 2 + y * I)‖ ^ 2 ≤ (3 * Real.exp (-(Real.pi * |y|) / 2)) ^ 2 := by
    have e : Real.exp (-(Real.pi * |y|) / 2) ^ 2 = Real.exp (-(Real.pi * |y|)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h, mul_pow, e, div_le_iff₀ hpos]
    calc Real.pi ≤ 9 / 2 := by linarith [Real.pi_le_four]
      _ = 9 * (Real.exp (-(Real.pi * |y|)) * (Real.exp (Real.pi * |y|) / 2)) := by
          rw [← mul_div_assoc, hE]
          ring
      _ ≤ 9 * (Real.exp (-(Real.pi * |y|)) * Real.cosh (Real.pi * y)) := by gcongr
      _ = 3 ^ 2 * Real.exp (-(Real.pi * |y|)) * Real.cosh (Real.pi * y) := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem real_Gamma_le_two {u : ℝ} (h1 : 1 / 2 ≤ u) (h2 : u ≤ 3 / 2) : Real.Gamma u ≤ 2 := by
  have hseg : u ∈ segment ℝ (1 / 2 : ℝ) (3 / 2) := by
    rw [segment_eq_Icc (by norm_num)]
    exact ⟨h1, h2⟩
  have h := Real.convexOn_Gamma.le_on_segment (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0)
    (by norm_num : (3 / 2 : ℝ) ∈ Ioi 0) hseg
  have h32 : Real.Gamma (3 / 2) = Real.Gamma (1 / 2) / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  rw [h32, Real.Gamma_one_half_eq] at h
  have hsqrt : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have hmax : max (Real.sqrt Real.pi) (Real.sqrt Real.pi / 2) ≤ 2 :=
    max_le hsqrt (by linarith [Real.sqrt_nonneg Real.pi])
  linarith

theorem one_add_mul_exp_neg_sq_le (u : ℝ) : (1 + u) * Real.exp (-u ^ 2) ≤ 2 := by
  have h1 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by
    have := Real.add_one_le_exp (u ^ 2)
    linarith
  have h2 : (1 + u) ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1 / 4)]
  have hE : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos := Real.exp_pos (-u ^ 2)
  calc (1 + u) * Real.exp (-u ^ 2) ≤ 2 * (1 + u ^ 2) * Real.exp (-u ^ 2) := by gcongr
    _ ≤ 2 * Real.exp (u ^ 2) * Real.exp (-u ^ 2) := by gcongr
    _ = 2 := by rw [mul_assoc, mul_comm (Real.exp (u ^ 2)), hE, mul_one]

open Complex.HadamardThreeLines in
theorem norm_Gamma_le_upper_pos {x y : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) (hy : 0 ≤ y) :
    ‖Complex.Gamma (x + y * I)‖ ≤
      6 * Real.exp 1 * (1 + y) ^ (x - 1 / 2) * Real.exp (-(Real.pi * y) / 2) := by
  set z₀ : ℂ := x + y * I with hz₀
  set F : ℂ → ℂ := fun z => Complex.Gamma z * Complex.exp (-((Real.pi : ℂ) / 2) * I * z) *
    Complex.exp ((z - z₀) ^ 2) with hF
  have hnormF : ∀ z : ℂ, ‖F z‖ = ‖Complex.Gamma z‖ * Real.exp (Real.pi * z.im / 2) *
      Real.exp ((z.re - x) ^ 2 - (z.im - y) ^ 2) := by
    intro z
    simp only [hF, norm_mul, Complex.norm_exp]
    congr 2
    · congr 1
      simp
      ring
    · simp [hz₀, sq]
  have hdiff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z := by
    intro z hz
    have hΓ : DifferentiableAt ℂ Complex.Gamma z := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact (hΓ.mul (by fun_prop)).mul (by fun_prop)
  have hz₀re : z₀.re = x := by simp [hz₀]
  have hz₀im : z₀.im = y := by simp [hz₀]
  have key := norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := z₀)
    (a := 3 * Real.exp 1) (b := 6 * Real.exp 1 * (1 + y)) (l := 1 / 2) (u := 3 / 2)
    (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [hnormF, hz₀re, hz₀im, sub_self, sub_self] at key
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.exp_zero, mul_one] at key
    set θ : ℝ := (x - 1 / 2) / (3 / 2 - 1 / 2) with hθ
    have hθ' : θ = x - 1 / 2 := by rw [hθ]; norm_num
    have hθ0 : 0 ≤ θ := by rw [hθ']; linarith
    have hθ1 : θ ≤ 1 := by rw [hθ']; linarith
    have h3e : 0 < 3 * Real.exp 1 := by positivity
    have hy1 : 0 < 1 + y := by linarith
    have hsplit : (6 * Real.exp 1 * (1 + y)) ^ θ =
        (3 * Real.exp 1) ^ θ * (2 : ℝ) ^ θ * (1 + y) ^ θ := by
      rw [show 6 * Real.exp 1 * (1 + y) = 3 * Real.exp 1 * 2 * (1 + y) by ring,
        Real.mul_rpow (by positivity) hy1.le, Real.mul_rpow h3e.le (by norm_num)]
    have hcomb : (3 * Real.exp 1) ^ (1 - θ) * (3 * Real.exp 1) ^ θ = 3 * Real.exp 1 := by
      rw [← Real.rpow_add h3e, sub_add_cancel, Real.rpow_one]
    have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
      calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
        _ = 2 := Real.rpow_one 2
    have hRHS : (3 * Real.exp 1) ^ (1 - θ) * (6 * Real.exp 1 * (1 + y)) ^ θ ≤
        6 * Real.exp 1 * (1 + y) ^ θ := by
      rw [hsplit]
      calc (3 * Real.exp 1) ^ (1 - θ) * ((3 * Real.exp 1) ^ θ * (2 : ℝ) ^ θ * (1 + y) ^ θ)
          = ((3 * Real.exp 1) ^ (1 - θ) * (3 * Real.exp 1) ^ θ) * (2 : ℝ) ^ θ * (1 + y) ^ θ := by
            ring
        _ = 3 * Real.exp 1 * (2 : ℝ) ^ θ * (1 + y) ^ θ := by rw [hcomb]
        _ ≤ 3 * Real.exp 1 * 2 * (1 + y) ^ θ := by gcongr
        _ = 6 * Real.exp 1 * (1 + y) ^ θ := by ring
    have hk := key.trans hRHS
    have hEpos : 0 < Real.exp (Real.pi * y / 2) := Real.exp_pos _
    have hEE : Real.exp (-(Real.pi * y) / 2) * Real.exp (Real.pi * y / 2) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    calc ‖Complex.Gamma z₀‖ = ‖Complex.Gamma z₀‖ * Real.exp (Real.pi * y / 2) *
          Real.exp (-(Real.pi * y) / 2) := by
          rw [mul_assoc, mul_comm (Real.exp (Real.pi * y / 2)), hEE, mul_one]
      _ ≤ 6 * Real.exp 1 * (1 + y) ^ θ * Real.exp (-(Real.pi * y) / 2) := by gcongr
      _ = 6 * Real.exp 1 * (1 + y) ^ (x - 1 / 2) * Real.exp (-(Real.pi * y) / 2) := by rw [hθ']
  · show z₀.re ∈ Icc (1 / 2 : ℝ) (3 / 2)
    rw [hz₀re]
    exact ⟨hx1, hx2⟩
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    have hw' : w ∈ verticalClosedStrip (1 / 2 : ℝ) (3 / 2) :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage continuous_re) hw
    exact (hdiff w (by have := hw'.1; linarith)).differentiableWithinAt
  · refine ⟨2 * Real.exp 1 * Real.exp (Real.pi * y / 2 + Real.pi ^ 2 / 16), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw1 : 1 / 2 ≤ w.re := hw.1
    have hw2 : w.re ≤ 3 / 2 := hw.2
    simp only [Function.comp_apply]
    rw [hnormF]
    have hG : ‖Complex.Gamma w‖ ≤ 2 :=
      (norm_Gamma_le_Gamma_re (by linarith)).trans (real_Gamma_le_two hw1 hw2)
    have hq : Real.pi * w.im / 2 - (w.im - y) ^ 2 ≤ Real.pi * y / 2 + Real.pi ^ 2 / 16 := by
      nlinarith [sq_nonneg (w.im - y - Real.pi / 4)]
    have hx : (w.re - x) ^ 2 ≤ 1 := by nlinarith
    calc ‖Complex.Gamma w‖ * Real.exp (Real.pi * w.im / 2) *
          Real.exp ((w.re - x) ^ 2 - (w.im - y) ^ 2)
        = ‖Complex.Gamma w‖ * Real.exp ((w.re - x) ^ 2) *
          Real.exp (Real.pi * w.im / 2 - (w.im - y) ^ 2) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ 2 * Real.exp 1 * Real.exp (Real.pi * y / 2 + Real.pi ^ 2 / 16) := by
          gcongr
  · intro w hw
    have hwre : w.re = 1 / 2 := hw
    have hwz : w = 1 / 2 + (w.im : ℂ) * I := by
      apply Complex.ext <;> simp [hwre]
    rw [hnormF, hwre]
    have hG := norm_Gamma_half_le w.im
    rw [← hwz] at hG
    have h1 : Real.exp (-(Real.pi * |w.im|) / 2) * Real.exp (Real.pi * w.im / 2) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have := le_abs_self w.im
      nlinarith [Real.pi_pos]
    have h2 : Real.exp ((1 / 2 - x) ^ 2 - (w.im - y) ^ 2) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (w.im - y)]
    calc ‖Complex.Gamma w‖ * Real.exp (Real.pi * w.im / 2) *
          Real.exp ((1 / 2 - x) ^ 2 - (w.im - y) ^ 2)
        ≤ 3 * Real.exp (-(Real.pi * |w.im|) / 2) * Real.exp (Real.pi * w.im / 2) *
          Real.exp 1 := by gcongr
      _ = 3 * (Real.exp (-(Real.pi * |w.im|) / 2) * Real.exp (Real.pi * w.im / 2)) *
          Real.exp 1 := by ring
      _ ≤ 3 * 1 * Real.exp 1 := by gcongr
      _ = 3 * Real.exp 1 := by ring
  · intro w hw
    have hwre : w.re = 3 / 2 := hw
    set v : ℂ := 1 / 2 + (w.im : ℂ) * I with hv
    have hwv : w = v + 1 := by
      apply Complex.ext <;> simp [hv, hwre]; norm_num
    have hv0 : v ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [hv] at this
    have hΓ : Complex.Gamma w = v * Complex.Gamma v := by
      rw [hwv, Complex.Gamma_add_one v hv0]
    have hvn : ‖v‖ ≤ 1 / 2 + |w.im| := by
      have := Complex.norm_le_abs_re_add_abs_im v
      simp [hv] at this
      linarith
    have hG := norm_Gamma_half_le w.im
    rw [hnormF, hwre, hΓ, norm_mul]
    have hloc : (1 / 2 + |w.im|) * Real.exp (-(w.im - y) ^ 2) ≤ 2 * (1 + y) := by
      have hb1 : 1 / 2 + |w.im| ≤ (1 + y) * (1 + |w.im - y|) := by
        have := abs_sub_abs_le_abs_sub w.im y
        rw [abs_of_nonneg hy] at this
        nlinarith [abs_nonneg (w.im - y)]
      have hb2 := one_add_mul_exp_neg_sq_le |w.im - y|
      rw [sq_abs] at hb2
      calc (1 / 2 + |w.im|) * Real.exp (-(w.im - y) ^ 2)
          ≤ (1 + y) * (1 + |w.im - y|) * Real.exp (-(w.im - y) ^ 2) := by gcongr
        _ = (1 + y) * ((1 + |w.im - y|) * Real.exp (-(w.im - y) ^ 2)) := by ring
        _ ≤ (1 + y) * 2 := by gcongr
        _ = 2 * (1 + y) := by ring
    have h1 : Real.exp (-(Real.pi * |w.im|) / 2) * Real.exp (Real.pi * w.im / 2) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have := le_abs_self w.im
      nlinarith [Real.pi_pos]
    have h2 : Real.exp ((3 / 2 - x) ^ 2 - (w.im - y) ^ 2) ≤
        Real.exp 1 * Real.exp (-(w.im - y) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc ‖v‖ * ‖Complex.Gamma v‖ * Real.exp (Real.pi * w.im / 2) *
          Real.exp ((3 / 2 - x) ^ 2 - (w.im - y) ^ 2)
        ≤ (1 / 2 + |w.im|) * (3 * Real.exp (-(Real.pi * |w.im|) / 2)) *
          Real.exp (Real.pi * w.im / 2) * (Real.exp 1 * Real.exp (-(w.im - y) ^ 2)) := by
          gcongr
      _ = 3 * Real.exp 1 * (Real.exp (-(Real.pi * |w.im|) / 2) * Real.exp (Real.pi * w.im / 2)) *
          ((1 / 2 + |w.im|) * Real.exp (-(w.im - y) ^ 2)) := by ring
      _ ≤ 3 * Real.exp 1 * 1 * (2 * (1 + y)) := by gcongr
      _ = 6 * Real.exp 1 * (1 + y) := by ring

/-- `1/2 ≤ x ≤ 3/2` 의 모든 `y` 에서 `‖Γ(x+iy)‖ ≤ 6e (1+|y|)^{x-1/2} e^{-π|y|/2}`. -/
theorem norm_Gamma_le_upper_half {x y : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) :
    ‖Complex.Gamma (x + y * I)‖ ≤
      6 * Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact norm_Gamma_le_upper_pos hx1 hx2 hy
  · have hc : (x : ℂ) + y * I = conj ((x : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hc, Complex.Gamma_conj, Complex.norm_conj, abs_of_nonpos hy]
    exact norm_Gamma_le_upper_pos hx1 hx2 (by linarith)

/-- `1/8 ≤ x ≤ 3/2` 에서 `‖Γ(x+iy)‖ ≤ 54e (1+|y|)^{x-1/2} e^{-π|y|/2}`. -/
theorem norm_Gamma_le_upper {x y : ℝ} (hx1 : 1 / 8 ≤ x) (hx2 : x ≤ 3 / 2) :
    ‖Complex.Gamma (x + y * I)‖ ≤
      54 * Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
  rcases le_or_gt (1 / 2) x with hx | hx
  · calc ‖Complex.Gamma (x + y * I)‖
        ≤ 6 * Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) :=
          norm_Gamma_le_upper_half hx hx2
      _ ≤ 54 * Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
          gcongr
          norm_num
  · set z : ℂ := x + y * I with hz
    have hzre : z.re = x := by simp [hz]
    have hzim : z.im = y := by simp [hz]
    have hz0 : z ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      rw [hzre] at this
      simp at this
      linarith
    have hz1 : z + 1 = ((x + 1 : ℝ) : ℂ) + y * I := by
      rw [hz]
      push_cast
      ring
    have hup := norm_Gamma_le_upper_half (x := x + 1) (y := y) (by linarith) (by linarith)
    rw [← hz1] at hup
    have hnz : (1 + |y|) / 9 ≤ ‖z‖ := by
      have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      rw [hzre, abs_of_pos (by linarith : (0 : ℝ) < x)] at h1
      rw [hzim] at h2
      rcases le_total (1 / 8) |y| with h | h
      · linarith
      · linarith
    have hy1 : 0 < 1 + |y| := by positivity
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hpow : (1 + |y|) ^ (x + 1 - 1 / 2) = (1 + |y|) ^ (x - 1 / 2) * (1 + |y|) := by
      rw [show x + 1 - 1 / 2 = (x - 1 / 2) + 1 by ring, Real.rpow_add hy1, Real.rpow_one]
    rw [hpow] at hup
    have hΓ : Complex.Gamma z = Complex.Gamma (z + 1) / z := by
      rw [Complex.Gamma_add_one z hz0]
      field_simp
    rw [hΓ, norm_div, div_le_iff₀ hzpos]
    have hE : 0 ≤ Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := by
      positivity
    calc ‖Complex.Gamma (z + 1)‖
        ≤ 6 * Real.exp 1 * ((1 + |y|) ^ (x - 1 / 2) * (1 + |y|)) *
          Real.exp (-(Real.pi * |y|) / 2) := hup
      _ = 54 * (Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2)) *
          ((1 + |y|) / 9) := by ring
      _ ≤ 54 * (Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2)) * ‖z‖ := by
          gcongr
      _ = 54 * Real.exp 1 * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) * ‖z‖ := by
          ring

/-- `‖sin w‖ ≤ e^{|Im w|}`. -/
theorem norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : 2 * Complex.sin w = (Complex.exp (-w * I) - Complex.exp (w * I)) * I :=
    Complex.two_sin w
  have hn : ‖2 * Complex.sin w‖ ≤ Real.exp |w.im| + Real.exp |w.im| := by
    rw [h2, norm_mul, Complex.norm_I, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.norm_exp]
    have e1 : (-w * I).re = w.im := by simp
    have e2 : (w * I).re = -w.im := by simp
    rw [e1, e2]
    gcongr
    · exact le_abs_self _
    · exact neg_le_abs _
  rw [norm_mul, Complex.norm_ofNat] at hn
  linarith

/-- `1/8 ≤ x ≤ 7/8` 에서 `‖Γ(x+iy)‖ ≥ (π/54e) (1+|y|)^{x-1/2} e^{-π|y|/2}`
(반사 공식 `Γ(z)Γ(1-z) = π/sin(πz)` 와 `‖sin(πz)‖ ≤ e^{π|y|}`). -/
theorem norm_Gamma_ge_lower {x y : ℝ} (hx1 : 1 / 8 ≤ x) (hx2 : x ≤ 7 / 8) :
    Real.pi / (54 * Real.exp 1) * (1 + |y|) ^ (x - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) ≤
      ‖Complex.Gamma (x + y * I)‖ := by
  set z : ℂ := x + y * I with hz
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have h1z : 1 - z = conj (((1 - x : ℝ) : ℂ) + y * I) := by
    apply Complex.ext <;> simp [hz]
  have hup := norm_Gamma_le_upper (x := 1 - x) (y := y) (by linarith) (by linarith)
  rw [← Complex.norm_conj, ← Complex.Gamma_conj, ← h1z] at hup
  have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have hre := congrArg Complex.re hk
    simp [hz] at hre
    have hxk : x = k := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp at hre
      linarith
    have hk0 : (0 : ℝ) < k := by rw [← hxk]; linarith
    have hk1 : (k : ℝ) < 1 := by rw [← hxk]; linarith
    have hk0' : 0 < k := by exact_mod_cast hk0
    have hk1' : k < 1 := by exact_mod_cast hk1
    omega
  have hsin_le : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |y|) := by
    have h := norm_sin_le_exp_abs_im (Real.pi * z)
    have him : ((Real.pi : ℂ) * z).im = Real.pi * y := by simp [hz]
    rw [him, abs_mul, abs_of_pos Real.pi_pos] at h
    exact h
  have hnorm : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ =
      Real.pi / ‖Complex.sin (Real.pi * z)‖ := by
    rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hsinpos : 0 < ‖Complex.sin (Real.pi * z)‖ := norm_pos_iff.mpr hsin_ne
  have hy1 : 0 < 1 + |y| := by positivity
  set P : ℝ := (1 + |y|) ^ (x - 1 / 2) with hP
  set Q : ℝ := (1 + |y|) ^ (1 - x - 1 / 2) with hQ
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, ← Real.rpow_add hy1, show x - 1 / 2 + (1 - x - 1 / 2) = (0 : ℝ) by ring,
      Real.rpow_zero]
  have hE : Real.exp (-(Real.pi * |y|) / 2) * Real.exp (-(Real.pi * |y|) / 2) *
      Real.exp (Real.pi * |y|) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
  have hQpos : 0 < Q := Real.rpow_pos_of_pos hy1 _
  have hG1pos : 0 < ‖Complex.Gamma (1 - z)‖ := by
    rcases (norm_nonneg (Complex.Gamma (1 - z))).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at hnorm
      exact (div_pos Real.pi_pos hsinpos).ne' hnorm.symm
  have key : Real.pi = ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ *
      ‖Complex.sin (Real.pi * z)‖ := by
    rw [hnorm, div_mul_cancel₀ _ hsinpos.ne']
  have hrhs : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (Real.pi * z)‖ ≤
      ‖Complex.Gamma z‖ * (54 * Real.exp 1 * Q * Real.exp (-(Real.pi * |y|) / 2)) *
        Real.exp (Real.pi * |y|) := by
    gcongr
  have h54 : 0 < 54 * Real.exp 1 := by positivity
  calc Real.pi / (54 * Real.exp 1) * P * Real.exp (-(Real.pi * |y|) / 2)
      = (‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (Real.pi * z)‖) /
          (54 * Real.exp 1) * P * Real.exp (-(Real.pi * |y|) / 2) := by rw [← key]
    _ ≤ (‖Complex.Gamma z‖ * (54 * Real.exp 1 * Q * Real.exp (-(Real.pi * |y|) / 2)) *
          Real.exp (Real.pi * |y|)) / (54 * Real.exp 1) * P *
          Real.exp (-(Real.pi * |y|) / 2) := by gcongr
    _ = ‖Complex.Gamma z‖ * (P * Q) * (Real.exp (-(Real.pi * |y|) / 2) *
          Real.exp (-(Real.pi * |y|) / 2) * Real.exp (Real.pi * |y|)) := by
        field_simp
    _ = ‖Complex.Gamma z‖ := by rw [hPQ, hE, mul_one, mul_one]

/-- 감마 비의 상수 `(54e)²/π`. -/
noncomputable def gammaRatioConst : ℝ := (54 * Real.exp 1) ^ 2 / Real.pi

theorem gammaRatioConst_pos : 0 < gammaRatioConst := by
  unfold gammaRatioConst
  have := Real.pi_pos
  positivity

/-- **감마 비의 상계.** 허수부가 같은 `w₁, w₂` 에서 `1/8 ≤ Re w₁ ≤ 3/2`, `1/8 ≤ Re w₂ ≤ 7/8` 이면
`‖Γ(w₁)‖ ≤ (54e)²/π · (1+|Im w₁|)^{Re w₁ - Re w₂} ‖Γ(w₂)‖`. -/
theorem norm_Gamma_ratio_le {w₁ w₂ : ℂ} (him : w₁.im = w₂.im) (h11 : 1 / 8 ≤ w₁.re)
    (h12 : w₁.re ≤ 3 / 2) (h21 : 1 / 8 ≤ w₂.re) (h22 : w₂.re ≤ 7 / 8) :
    ‖Complex.Gamma w₁‖ ≤
      gammaRatioConst * (1 + |w₁.im|) ^ (w₁.re - w₂.re) * ‖Complex.Gamma w₂‖ := by
  have hw₁ : w₁ = (w₁.re : ℂ) + (w₁.im : ℂ) * I := (Complex.re_add_im w₁).symm
  have hw₂ : w₂ = (w₂.re : ℂ) + (w₁.im : ℂ) * I := by
    rw [him]
    exact (Complex.re_add_im w₂).symm
  have hup := norm_Gamma_le_upper (x := w₁.re) (y := w₁.im) h11 h12
  have hlo := norm_Gamma_ge_lower (x := w₂.re) (y := w₁.im) h21 h22
  rw [← hw₁] at hup
  rw [← hw₂] at hlo
  set y := w₁.im with hy
  have hy1 : 0 < 1 + |y| := by positivity
  have hsplit : (1 + |y|) ^ (w₁.re - 1 / 2) =
      (1 + |y|) ^ (w₁.re - w₂.re) * (1 + |y|) ^ (w₂.re - 1 / 2) := by
    rw [← Real.rpow_add hy1]
    ring_nf
  have hπ := Real.pi_pos
  have h54 : 0 < 54 * Real.exp 1 := by positivity
  calc ‖Complex.Gamma w₁‖
      ≤ 54 * Real.exp 1 * (1 + |y|) ^ (w₁.re - 1 / 2) * Real.exp (-(Real.pi * |y|) / 2) := hup
    _ = gammaRatioConst * (1 + |y|) ^ (w₁.re - w₂.re) *
          (Real.pi / (54 * Real.exp 1) * (1 + |y|) ^ (w₂.re - 1 / 2) *
            Real.exp (-(Real.pi * |y|) / 2)) := by
        rw [hsplit, gammaRatioConst]
        field_simp
    _ ≤ gammaRatioConst * (1 + |y|) ^ (w₁.re - w₂.re) * ‖Complex.Gamma w₂‖ := by
        have := gammaRatioConst_pos
        gcongr

/-- `Re w₁ ≤ Re w₂` 이면 `‖Γ(w₁)‖ ≤ (54e)²/π · ‖Γ(w₂)‖`. -/
theorem norm_Gamma_le_of_re_le {w₁ w₂ : ℂ} (him : w₁.im = w₂.im) (h11 : 1 / 8 ≤ w₁.re)
    (h12 : w₁.re ≤ w₂.re) (h22 : w₂.re ≤ 7 / 8) :
    ‖Complex.Gamma w₁‖ ≤ gammaRatioConst * ‖Complex.Gamma w₂‖ := by
  have h := norm_Gamma_ratio_le him h11 (by linarith) (by linarith) h22
  have hy1 : 1 ≤ 1 + |w₁.im| := by linarith [abs_nonneg w₁.im]
  have hp : (1 + |w₁.im|) ^ (w₁.re - w₂.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
  have := gammaRatioConst_pos
  calc ‖Complex.Gamma w₁‖
      ≤ gammaRatioConst * (1 + |w₁.im|) ^ (w₁.re - w₂.re) * ‖Complex.Gamma w₂‖ := h
    _ ≤ gammaRatioConst * 1 * ‖Complex.Gamma w₂‖ := by gcongr
    _ = gammaRatioConst * ‖Complex.Gamma w₂‖ := by ring

end Gear.PD.Ch2.RH.GammaVertical

/-! ## 쓰인 공리 -/

