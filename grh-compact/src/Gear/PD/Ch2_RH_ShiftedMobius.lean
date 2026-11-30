-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_MobiusSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.DSlope

/-!
# 제2장: 이동된 매끈한 뫼비우스 합

이름공간은 `Gear.PD.Ch2.RH.ShiftedMobius` 이다.
`P_X(w) = ∑_{n ≥ 1} μ(n) n^{-w} e^{-n/X}` (`smoothMob`), `ζ⁻¹` 를 `s = 1` 에서 `0` 으로 이은
`zetaInv`, 이동 핵 `K(z) = Γ(z+1) X^{z} · dslope (z ↦ ζ⁻¹(w+z)) 0 z` (`shiftKernel`) 로 둔다.

* `norm_smoothMob_sub_sum_le`: `Re w ≥ 0` 에서 `‖P_X(w) - ∑_{n < N} μ(n) n^{-w} e^{-n/X}‖ ≤ ∑_{n ≥ N} e^{-n/X}`.
* `tendsto_smoothMob_atTop`: `Re w > 1` 에서 `X → ∞` 이면 `P_X(w) → ζ(w)⁻¹`.
* `smoothMob_eq_integral`: `P_X(w) = (1/2π) ∫ Γ(2+iy) X^{2+iy} ζ(w+2+iy)⁻¹ dy`.
* `shiftKernel_of_ne`: `z ≠ 0` 에서 `K(z) = Γ(z) X^{z} (ζ⁻¹(w+z) - ζ⁻¹(w))`.
* `integral_shiftKernel_shift`: 리만 가설 아래 `Re w = 1/2 + ε` (`0 < ε ≤ 1/4`), `X ≥ 1` 에서
  `∫ K(2+iy) dy = ∫ K(-ε/2+iy) dy` (예외 집합 `{0, 1-w}` 의 직사각형 코시 정리).
* `smoothMob_sub_eq_integral`: `P_X(w) - e^{-1/X} ζ(w)⁻¹ = (1/2π) ∫ K(-ε/2+iy) dy`.
* `norm_smoothMob_sub_inv_zeta_le`: 리만 가설 아래
  `‖P_X(w) - ζ(w)⁻¹‖ ≤ K X^{-ε/2} (1 + |Im w|)^{1/8}` (`Re w = 1/2 + ε`, `X ≥ 1`).
-/

section

namespace Gear.PD.Ch2.RH.ShiftedMobius

open Gear.PD.Ch2.RH.ZetaGrowth Gear.PD.Ch2.RH.MobiusSum
open Complex Filter Topology MeasureTheory Set
open scoped Interval

local notation "mobC" => (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))

/-! ## 1. 매끈한 뫼비우스 급합 -/

/-- `n` 번째 항 `μ(n) n^{-w} e^{-n/X}`. -/
noncomputable def smoothMobTerm (X : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  LSeries.term mobC w n * Complex.exp (-(n : ℂ) / X)

/-- `P_X(w) = ∑_{n ≥ 1} μ(n) n^{-w} e^{-n/X}`. -/
noncomputable def smoothMob (X : ℝ) (w : ℂ) : ℂ := ∑' n : ℕ, smoothMobTerm X w n

theorem norm_cexp_neg_div (X : ℝ) (n : ℕ) :
    ‖Complex.exp (-(n : ℂ) / X)‖ = Real.exp (-(n : ℝ) / X) := by
  have h : (-(n : ℂ) / X) = ((-(n : ℝ) / X : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal]

theorem norm_term_mobius_le_one {w : ℂ} (hw : 0 ≤ w.re) (n : ℕ) :
    ‖LSeries.term mobC w n‖ ≤ 1 := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · norm_num
  · rw [Complex.norm_intCast]
    have h1 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 : 1 ≤ (n : ℝ) ^ w.re :=
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hw
    rw [div_le_one (by linarith)]
    linarith

theorem norm_smoothMobTerm_le {X : ℝ} {w : ℂ} (hw : 0 ≤ w.re) (n : ℕ) :
    ‖smoothMobTerm X w n‖ ≤ Real.exp (-(n : ℝ) / X) := by
  rw [smoothMobTerm, norm_mul, norm_cexp_neg_div]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (norm_term_mobius_le_one hw n)

theorem summable_exp_neg_div {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => Real.exp (-(n : ℝ) / X)) := by
  have hr : Real.exp (-1 / X) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hX)
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr (fun n => ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem summable_smoothMobTerm {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : 0 ≤ w.re) :
    Summable (smoothMobTerm X w) :=
  Summable.of_norm_bounded (summable_exp_neg_div hX) (norm_smoothMobTerm_le hw)

/-- 꼬리 `∑_{n ≥ N} e^{-n/X}`. -/
noncomputable def expTail (X : ℝ) (N : ℕ) : ℝ := ∑' n : ℕ, Real.exp (-((n + N : ℕ) : ℝ) / X)

theorem norm_smoothMob_sub_sum_le {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : 0 ≤ w.re) (N : ℕ) :
    ‖smoothMob X w - ∑ n ∈ Finset.range N, smoothMobTerm X w n‖ ≤ expTail X N := by
  have hs := summable_smoothMobTerm hX hw
  have heq := hs.sum_add_tsum_nat_add N
  rw [smoothMob, ← heq, add_sub_cancel_left]
  have hb : Summable (fun n : ℕ => Real.exp (-((n + N : ℕ) : ℝ) / X)) :=
    (summable_nat_add_iff N).mpr (summable_exp_neg_div hX)
  have hn : Summable (fun n : ℕ => ‖smoothMobTerm X w (n + N)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_smoothMobTerm_le hw (n + N)) hb
  calc ‖∑' n : ℕ, smoothMobTerm X w (n + N)‖ ≤ ∑' n : ℕ, ‖smoothMobTerm X w (n + N)‖ :=
        norm_tsum_le_tsum_norm hn
    _ ≤ expTail X N := Summable.tsum_le_tsum (fun n => norm_smoothMobTerm_le hw (n + N)) hn hb

theorem tendsto_expTail (X : ℝ) : Tendsto (expTail X) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun n : ℕ => Real.exp (-(n : ℝ) / X))

theorem inv_riemannZeta_eq_tsum {w : ℂ} (hw : 1 < w.re) :
    (riemannZeta w)⁻¹ = ∑' n : ℕ, LSeries.term mobC w n := by
  have h := LSeries_one_mul_Lseries_moebius hw
  rw [LSeries_one_eq_riemannZeta hw] at h
  exact (eq_inv_of_mul_eq_one_right h).symm

/-- `Re w > 1` 에서 `X → ∞` 이면 `P_X(w) → ζ(w)⁻¹`. -/
theorem tendsto_smoothMob_atTop {w : ℂ} (hw : 1 < w.re) :
    Tendsto (fun X : ℝ => smoothMob X w) atTop (𝓝 (riemannZeta w)⁻¹) := by
  rw [inv_riemannZeta_eq_tsum hw]
  have hsum : Summable (fun n => ‖LSeries.term mobC w n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hw)
  refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_) ?_
  · have h0 : Tendsto (fun X : ℝ => -(n : ℝ) / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun X : ℝ => -(n : ℂ) / X) atTop (𝓝 0) := by
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h0
      rw [Complex.ofReal_zero] at h2
      refine h2.congr (fun X => ?_)
      simp
    have h3 : Tendsto (fun X : ℝ => Complex.exp (-(n : ℂ) / X)) atTop (𝓝 1) := by
      have := (Complex.continuous_exp.tendsto 0).comp h1
      rwa [Complex.exp_zero] at this
    have h4 := (tendsto_const_nhds (x := LSeries.term mobC w n)).mul h3
    rw [mul_one] at h4
    exact h4
  · filter_upwards [eventually_gt_atTop 0] with X hX n
    rw [smoothMobTerm, norm_mul, norm_cexp_neg_div]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by simp) hX.le

/-! ## 2. `Re z = 2` 위의 멜린 항등식 -/

/-- `Re z = 2` 위의 `n` 번째 항 `Γ(z) X^{z} μ(n) n^{-(w+z)}`, `z = 2 + iy`. -/
noncomputable def shiftLineTerm (X : ℝ) (w : ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  Complex.Gamma (((2 : ℝ) : ℂ) + y * I) * (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) *
    LSeries.term mobC (w + (((2 : ℝ) : ℂ) + y * I)) n

theorem smoothMobTerm_pointwise {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) (w z : ℂ) :
    LSeries.term mobC w n * ((((n : ℝ) / X : ℝ) : ℂ) ^ (-z) * Complex.Gamma z) =
      Complex.Gamma z * (X : ℂ) ^ z * LSeries.term mobC (w + z) n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnw : (n : ℂ) ^ w ≠ 0 := fun h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hnz : (n : ℂ) ^ z ≠ 0 := fun h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  simp only [LSeries.term_def, hn, ↓reduceIte]
  have h1 : (((n : ℝ) / X : ℝ) : ℂ) ^ (-z) = (X : ℂ) ^ z / (n : ℂ) ^ z := by
    have hc : (((n : ℝ) / X : ℝ) : ℂ) = ((n : ℝ) : ℂ) / (X : ℂ) := by push_cast; ring
    rw [hc, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hX.le, Complex.cpow_neg,
      Complex.cpow_neg, Complex.ofReal_natCast, inv_div_inv]
  have h2 : (n : ℂ) ^ (w + z) = (n : ℂ) ^ w * (n : ℂ) ^ z := Complex.cpow_add _ _ hn'
  rw [h1, h2]
  field_simp

theorem smoothMobTerm_eq_integral {X : ℝ} (hX : 0 < X) (w : ℂ) (n : ℕ) :
    smoothMobTerm X w n = (1 / (2 * Real.pi)) * ∫ y : ℝ, shiftLineTerm X w n y := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [smoothMobTerm, shiftLineTerm, LSeries.term]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : 0 < (n : ℝ) / X := div_pos hn0 hX
  have hexp : Complex.exp (-(n : ℂ) / X) = ((Real.exp (-((n : ℝ) / X)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [smoothMobTerm, hexp, exp_neg_eq_integral hu, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact smoothMobTerm_pointwise hX hn w _

theorem norm_shiftLineTerm {X : ℝ} (hX : 0 < X) (w : ℂ) (n : ℕ) (y : ℝ) :
    ‖shiftLineTerm X w n y‖ = X ^ (2 : ℝ) * ‖LSeries.term mobC ((w.re + 2 : ℝ) : ℂ) n‖ *
      ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ := by
  have hre1 : (w + (((2 : ℝ) : ℂ) + y * I)).re = (((w.re + 2 : ℝ) : ℂ)).re := by simp
  have hre2 : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
  rw [shiftLineTerm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, hre2,
    LSeries.norm_term_eq, LSeries.norm_term_eq, hre1]
  ring

theorem continuous_shiftLineTerm {X : ℝ} (hX : 0 < X) (w : ℂ) (n : ℕ) :
    Continuous (shiftLineTerm X w n) := by
  have h1 := continuous_Gamma_line_two
  have h2 : Continuous fun y : ℝ => (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) :=
    (by fun_prop : Continuous fun y : ℝ => ((2 : ℝ) : ℂ) + y * I).const_cpow
      (Or.inl (by exact_mod_cast hX.ne'))
  have h3 := continuous_term_line mobC n (w + ((2 : ℝ) : ℂ))
  have h3' : Continuous fun y : ℝ =>
      LSeries.term mobC (w + (((2 : ℝ) : ℂ) + y * I)) n := by
    refine h3.congr fun y => ?_
    rw [add_assoc]
  exact (h1.mul h2).mul h3'

theorem integrable_shiftLineTerm {X : ℝ} (hX : 0 < X) (w : ℂ) (n : ℕ) :
    Integrable (shiftLineTerm X w n) := by
  refine (integrable_Gamma_line_two.norm.const_mul
    (X ^ (2 : ℝ) * ‖LSeries.term mobC ((w.re + 2 : ℝ) : ℂ) n‖)).mono'
    (continuous_shiftLineTerm hX w n).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_shiftLineTerm hX w n y]

theorem summable_integral_norm_shiftLineTerm {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : -1 < w.re) :
    Summable fun n : ℕ => ∫ y : ℝ, ‖shiftLineTerm X w n y‖ := by
  have hS : Summable fun n : ℕ => ‖LSeries.term mobC ((w.re + 2 : ℝ) : ℂ) n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simp; linarith))
  refine (hS.mul_left (X ^ (2 : ℝ) * ∫ y : ℝ, ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖)).congr
    (fun n => ?_)
  simp_rw [norm_shiftLineTerm hX w n]
  rw [integral_const_mul]
  ring

theorem tsum_shiftLineTerm {X : ℝ} {w : ℂ} (hw : -1 < w.re) (y : ℝ) :
    ∑' n : ℕ, shiftLineTerm X w n y =
      Complex.Gamma (((2 : ℝ) : ℂ) + y * I) * (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) *
        (riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)))⁻¹ := by
  simp only [shiftLineTerm]
  rw [tsum_mul_left]
  have hre : 1 < (w + (((2 : ℝ) : ℂ) + y * I)).re := by simp; linarith
  rw [inv_riemannZeta_eq_tsum hre]

/-- **`Re z = 2` 위의 멜린 항등식.** `X > 0`, `Re w > -1` 에서
`P_X(w) = (1/2π) ∫ Γ(2+iy) X^{2+iy} ζ(w+2+iy)⁻¹ dy`. -/
theorem smoothMob_eq_integral {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : -1 < w.re) :
    smoothMob X w = (1 / (2 * Real.pi)) *
      ∫ y : ℝ, Complex.Gamma (((2 : ℝ) : ℂ) + y * I) * (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) *
        (riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)))⁻¹ := by
  calc smoothMob X w
      = ∑' n : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, shiftLineTerm X w n y :=
        tsum_congr (smoothMobTerm_eq_integral hX w)
    _ = (1 / (2 * (Real.pi : ℂ))) * ∑' n : ℕ, ∫ y : ℝ, shiftLineTerm X w n y := tsum_mul_left
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, ∑' n : ℕ, shiftLineTerm X w n y := by
        rw [integral_tsum_of_summable_integral_norm (integrable_shiftLineTerm hX w)
          (summable_integral_norm_shiftLineTerm hX hw)]
    _ = _ := by simp_rw [tsum_shiftLineTerm hw]

/-- `X > 0` 에서 `e^{-1/X} = (1/2π) ∫ Γ(2+iy) X^{2+iy} dy`. -/
theorem exp_neg_inv_eq_integral {X : ℝ} (hX : 0 < X) :
    ((Real.exp (-(1 / X)) : ℝ) : ℂ) = (1 / (2 * Real.pi)) *
      ∫ y : ℝ, Complex.Gamma (((2 : ℝ) : ℂ) + y * I) * (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) := by
  rw [exp_neg_eq_integral (div_pos one_pos hX)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have harg : (X : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hX.le]
    exact Real.pi_pos.ne
  have h : (((1 / X : ℝ)) : ℂ) ^ (-(((2 : ℝ) : ℂ) + y * I)) =
      (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div, Complex.cpow_neg,
      Complex.inv_cpow _ _ harg, inv_inv]
  simp only []
  rw [h, mul_comm]

/-! ## 3. `ζ⁻¹` 의 연속 이음과 이동 핵 -/

/-- `ζ(s)⁻¹` 을 `s = 1` 에서 `0` 으로 이은 함수. -/
noncomputable def zetaInv : ℂ → ℂ := Function.update (fun s => (riemannZeta s)⁻¹) 1 0

theorem zetaInv_of_ne {s : ℂ} (hs : s ≠ 1) : zetaInv s = (riemannZeta s)⁻¹ :=
  Function.update_of_ne hs _ _

theorem tendsto_inv_riemannZeta_one :
    Tendsto (fun s => (riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have := ((continuous_sub_right (1 : ℂ)).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
    simpa using this
  have h2 := h1.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]

theorem continuousAt_zetaInv_one : ContinuousAt zetaInv 1 := by
  unfold zetaInv
  exact continuousAt_update_same.mpr tendsto_inv_riemannZeta_one

theorem zetaInv_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    zetaInv =ᶠ[𝓝 s] fun s => (riemannZeta s)⁻¹ :=
  Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hs) fun _ hv => zetaInv_of_ne hv

theorem differentiableAt_zetaInv {s : ℂ} (hs : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ zetaInv s :=
  ((differentiableAt_riemannZeta hs).inv hζ).congr_of_eventuallyEq (zetaInv_eventuallyEq hs)

theorem continuousAt_zetaInv_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    ContinuousAt zetaInv s := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact continuousAt_zetaInv_one
  · exact (differentiableAt_zetaInv hs1 (riemannZeta_ne_zero_of_rh hRH hs hs1)).continuousAt

/-- 이동 핵 `K(z) = Γ(z+1) X^{z} · dslope (z ↦ ζ⁻¹(w+z)) 0 z`. -/
noncomputable def shiftKernel (X : ℝ) (w z : ℂ) : ℂ :=
  Complex.Gamma (z + 1) * (X : ℂ) ^ z * dslope (fun z => zetaInv (w + z)) 0 z

/-- `z ≠ 0` 에서 `K(z) = Γ(z) X^{z} (ζ⁻¹(w+z) - ζ⁻¹(w))`. -/
theorem shiftKernel_of_ne {X : ℝ} {w z : ℂ} (hz : z ≠ 0) :
    shiftKernel X w z = Complex.Gamma z * (X : ℂ) ^ z * (zetaInv (w + z) - zetaInv w) := by
  rw [shiftKernel, dslope_of_ne _ hz, slope_def_field, Complex.Gamma_add_one z hz]
  simp only [add_zero, sub_zero]
  field_simp

theorem differentiableAt_Gamma_add_one {z : ℂ} (hz : -1 < z.re) :
    DifferentiableAt ℂ (fun z => Complex.Gamma (z + 1)) z := by
  have hΓ : DifferentiableAt ℂ Complex.Gamma (z + 1) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have h := congrArg Complex.re hm
    simp at h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact hΓ.comp z (differentiableAt_id.add_const 1)

theorem continuousAt_shiftKernel (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X) {w z : ℂ}
    (hw1 : w ≠ 1) (hwζ : riemannZeta w ≠ 0) (hwz : 1 / 2 < (w + z).re) (hz : -1 < z.re) :
    ContinuousAt (shiftKernel X w) z := by
  have h1 : ContinuousAt (fun z => Complex.Gamma (z + 1)) z :=
    (differentiableAt_Gamma_add_one hz).continuousAt
  have h2 : ContinuousAt (fun z : ℂ => (X : ℂ) ^ z) z :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hX.ne'))).continuousAt
  have h3 : ContinuousAt (dslope (fun z => zetaInv (w + z)) 0) z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [continuousAt_dslope_same]
      have hd : DifferentiableAt ℂ zetaInv (w + 0) := by
        rw [add_zero]
        exact differentiableAt_zetaInv hw1 hwζ
      exact hd.comp (0 : ℂ) ((differentiableAt_const w).add differentiableAt_id)
    · rw [continuousAt_dslope_of_ne hz0]
      exact ContinuousAt.comp (g := zetaInv) (f := fun z => w + z)
        (continuousAt_zetaInv_of_rh hRH hwz) (by fun_prop)
  exact (h1.mul h2).mul h3

theorem differentiableAt_shiftKernel (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X) {w z : ℂ}
    (hz0 : z ≠ 0) (hwz1 : w + z ≠ 1) (hwz : 1 / 2 < (w + z).re) (hz : -1 < z.re) :
    DifferentiableAt ℂ (shiftKernel X w) z := by
  have h1 := differentiableAt_Gamma_add_one hz
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) z :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hX.ne'))
  have h3 : DifferentiableAt ℂ (dslope (fun z => zetaInv (w + z)) 0) z := by
    rw [differentiableAt_dslope_of_ne hz0]
    have hd := differentiableAt_zetaInv hwz1 (riemannZeta_ne_zero_of_rh hRH hwz hwz1)
    exact hd.comp z ((differentiableAt_const w).add differentiableAt_id)
  exact (h1.mul h2).mul h3

/-! ## 4. 직사각형 등고선 이동 -/

theorem re_lt_one_of_shift {ε : ℝ} (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : w.re = 1 / 2 + ε) : w ≠ 1 := by
  intro h
  rw [h, Complex.one_re] at hw
  linarith

/-- 직사각형 `[-ε/2, 2] × [-T, T]` 위의 코시 정리 (예외 집합 `{0, 1-w}`). -/
theorem rect_shiftKernel_eq_zero (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : w.re = 1 / 2 + ε) {T : ℝ} :
    (∫ x : ℝ in (-ε / 2)..2, shiftKernel X w (x + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-ε / 2)..2, shiftKernel X w (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, shiftKernel X w (((2 : ℝ) : ℂ) + y * I)) -
      I • (∫ y : ℝ in (-T)..T, shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)) = 0 := by
  set c : ℝ := -ε / 2 with hc
  have hw1 := re_lt_one_of_shift hε' hw
  have hwζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_rh hRH (by rw [hw]; linarith) hw1
  have hc2 : c ≤ 2 := by linarith
  have Hc : ContinuousOn (shiftKernel X w) ([[c, 2]] ×ℂ [[-T, T]]) := by
    intro z hz
    have hre : c ≤ z.re := by
      have h1 : z.re ∈ [[c, 2]] := hz.1
      rw [Set.uIcc_of_le hc2] at h1
      exact h1.1
    exact (continuousAt_shiftKernel hRH hX hw1 hwζ (by simp [hw]; linarith)
      (by linarith)).continuousWithinAt
  have Hd : ∀ z ∈ Ioo (min c 2) (max c 2) ×ℂ Ioo (min (-T) T) (max (-T) T) \ {0, 1 - w},
      DifferentiableAt ℂ (shiftKernel X w) z := by
    intro z hz
    have hz2 := hz.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz2
    have hre : c ≤ z.re := by
      have h1 : z.re ∈ Ioo (min c 2) (max c 2) := hz.1.1
      rw [min_eq_left hc2] at h1
      exact h1.1.le
    have hz1 : w + z ≠ 1 := fun h => hz2.2 (by rw [← h]; ring)
    exact differentiableAt_shiftKernel hRH hX hz2.1 hz1 (by simp [hw]; linarith) (by linarith)
  have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (shiftKernel X w)
    (⟨c, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) {0, 1 - w} ((Set.countable_singleton _).insert 0) Hc Hd
  exact h

/-- 리만 가설 아래 `Re σ' ∈ (1/2, 1)` 의 세로선 위에서 `‖ζ(s)⁻¹‖ ≤ B (1 + |Im s|)^{1/8}`. -/
theorem inv_zeta_line_bound_eighth (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ)
    (h2 : σ < 1) :
    ∃ B > 0, ∀ s : ℂ, s.re = σ → ‖(riemannZeta s)⁻¹‖ ≤ B * (1 + |s.im|) ^ (1 / 8 : ℝ) := by
  obtain ⟨C, hC, hCb⟩ := inv_zeta_growth_of_rh hRH (σ - 1 / 2) (1 / 8) (by linarith)
    (by linarith) (by norm_num)
  obtain ⟨B₀, hB₀⟩ := exists_bound_inv_zeta_segment hRH h1 h2
  refine ⟨C + |B₀| + 1, by positivity, fun s hs => ?_⟩
  have hp : 1 ≤ (1 + |s.im|) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  rcases le_or_gt |s.im| 2 with h | h
  · have hs' : s = (σ : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp [hs]
    have hb := hB₀ s.im h
    rw [← hs'] at hb
    calc ‖(riemannZeta s)⁻¹‖ ≤ B₀ := hb
      _ ≤ (C + |B₀| + 1) * 1 := by linarith [le_abs_self B₀]
      _ ≤ (C + |B₀| + 1) * (1 + |s.im|) ^ (1 / 8 : ℝ) := by gcongr
  · have hb := hCb s (by linarith) (by linarith) h.le
    calc ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ (1 / 8 : ℝ) := hb
      _ ≤ C * (1 + |s.im|) ^ (1 / 8 : ℝ) := by
          gcongr
          linarith
      _ ≤ (C + |B₀| + 1) * (1 + |s.im|) ^ (1 / 8 : ℝ) := by
          gcongr
          linarith [abs_nonneg B₀]

theorem one_add_abs_add_rpow_le (a b : ℝ) :
    (1 + |a + b|) ^ (1 / 8 : ℝ) ≤ (1 + |a|) ^ (1 / 8 : ℝ) * (1 + |b|) := by
  have hab : 1 + |a + b| ≤ (1 + |a|) * (1 + |b|) := by
    have := abs_add_le a b
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hb1 : 1 ≤ 1 + |b| := by linarith [abs_nonneg b]
  calc (1 + |a + b|) ^ (1 / 8 : ℝ) ≤ ((1 + |a|) * (1 + |b|)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hab (by norm_num)
    _ = (1 + |a|) ^ (1 / 8 : ℝ) * (1 + |b|) ^ (1 / 8 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (1 + |a|) ^ (1 / 8 : ℝ) * (1 + |b|) := by
        gcongr
        calc (1 + |b|) ^ (1 / 8 : ℝ) ≤ (1 + |b|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
          _ = 1 + |b| := Real.rpow_one _

/-- 가로변 `-ε/2 ≤ x ≤ 2`, `|σ| = T ≥ |Im w| + 2` 에서 `‖K(x + iσ)‖ ≤ K₀/T²`. -/
theorem norm_shiftKernel_horizontal_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) {X : ℝ} (hX : 1 ≤ X) {w : ℂ} (hw : w.re = 1 / 2 + ε) :
    ∃ K₀ : ℝ, ∀ T : ℝ, |w.im| + 2 ≤ T → ∀ x : ℝ, -ε / 2 ≤ x → x ≤ 2 → ∀ σ : ℝ, |σ| = T →
      ‖shiftKernel X w (x + σ * I)‖ ≤ K₀ / T ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hw1 := re_lt_one_of_shift hε' hw
  obtain ⟨B, hB, hBb⟩ := inv_zeta_le_mul_abs_im hRH (ε / 2) (by linarith) (by linarith)
  set Z₀ := ‖(riemannZeta w)⁻¹‖ with hZ₀
  refine ⟨24 * X ^ (2 : ℝ) * (2 * B + Z₀), fun T hT x hx1 hx2 σ hσ => ?_⟩
  have hwi := abs_nonneg w.im
  have hT2 : 2 ≤ T := by linarith
  have hre : ((x : ℂ) + σ * I).re = x := by simp
  have him : ((x : ℂ) + σ * I).im = σ := by simp
  have hz0 : (x : ℂ) + σ * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [him, Complex.zero_im] at this
    rw [this, abs_zero] at hσ
    linarith
  have hsim : (w + ((x : ℂ) + σ * I)).im = w.im + σ := by simp
  have hsre : (w + ((x : ℂ) + σ * I)).re = 1 / 2 + ε + x := by simp [hw]
  have habs : 2 ≤ |w.im + σ| := by
    have := abs_sub_abs_le_abs_sub σ (-w.im)
    rw [abs_neg, sub_neg_eq_add, add_comm σ] at this
    linarith
  have hwz : w + ((x : ℂ) + σ * I) ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hsim, Complex.one_im] at this
    rw [this, abs_zero] at habs
    linarith
  rw [shiftKernel_of_ne hz0, zetaInv_of_ne hwz, zetaInv_of_ne hw1, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hX0, hre]
  have hG := norm_Gamma_mul_abs_im_pow_le (w := (x : ℂ) + σ * I) (by rw [hre]; linarith)
    (by rw [hre]; exact hx2)
  rw [him, hσ] at hG
  have hζ := hBb (w + ((x : ℂ) + σ * I)) (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    (by rw [hsim]; exact habs)
  rw [hsim] at hζ
  have hdiff : ‖(riemannZeta (w + ((x : ℂ) + σ * I)))⁻¹ - (riemannZeta w)⁻¹‖ ≤
      (2 * B + Z₀) * T := by
    have h1 : |w.im + σ| ≤ |w.im| + T := by
      rw [← hσ]
      exact abs_add_le _ _
    have h2 : Z₀ ≤ Z₀ * T := le_mul_of_one_le_right (norm_nonneg _) (by linarith)
    calc ‖(riemannZeta (w + ((x : ℂ) + σ * I)))⁻¹ - (riemannZeta w)⁻¹‖
        ≤ ‖(riemannZeta (w + ((x : ℂ) + σ * I)))⁻¹‖ + Z₀ := norm_sub_le _ _
      _ ≤ B * (|w.im| + T) + Z₀ * T := by
          gcongr
          exact hζ.trans (by gcongr)
      _ ≤ (2 * B + Z₀) * T := by nlinarith
  have hXx : X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hx2
  have hT0 : 0 < T := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc ‖Complex.Gamma ((x : ℂ) + σ * I)‖ * X ^ x *
        ‖(riemannZeta (w + ((x : ℂ) + σ * I)))⁻¹ - (riemannZeta w)⁻¹‖ * T ^ 2
      ≤ ‖Complex.Gamma ((x : ℂ) + σ * I)‖ * X ^ (2 : ℝ) * ((2 * B + Z₀) * T) * T ^ 2 := by
        gcongr
    _ = X ^ (2 : ℝ) * (2 * B + Z₀) * (‖Complex.Gamma ((x : ℂ) + σ * I)‖ * T ^ 3) := by ring
    _ ≤ X ^ (2 : ℝ) * (2 * B + Z₀) * 24 := by gcongr
    _ = 24 * X ^ (2 : ℝ) * (2 * B + Z₀) := by ring

theorem integrable_shiftKernel_two (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : w.re = 1 / 2 + ε) :
    Integrable (fun y : ℝ => shiftKernel X w (((2 : ℝ) : ℂ) + y * I)) := by
  have hw1 := re_lt_one_of_shift hε' hw
  have hwζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_rh hRH (by rw [hw]; linarith) hw1
  obtain ⟨C₃, hC₃, hC₃b⟩ := inv_zeta_bounded_right_of_one 1 one_pos
  have hcont : Continuous (fun y : ℝ => shiftKernel X w (((2 : ℝ) : ℂ) + y * I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact ContinuousAt.comp (g := shiftKernel X w) (f := fun y : ℝ => ((2 : ℝ) : ℂ) + y * I)
      (continuousAt_shiftKernel hRH hX hw1 hwζ (by simp [hw]; linarith) (by simp; norm_num))
      (by fun_prop)
  refine (integrable_Gamma_line_two.norm.const_mul
    (X ^ (2 : ℝ) * (C₃ + ‖(riemannZeta w)⁻¹‖))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hz0 : ((2 : ℝ) : ℂ) + y * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hre : (w + (((2 : ℝ) : ℂ) + y * I)).re = 5 / 2 + ε := by simp [hw]; ring
  have hwz : w + (((2 : ℝ) : ℂ) + y * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hre, Complex.one_re] at this
    linarith
  rw [shiftKernel_of_ne hz0, zetaInv_of_ne hwz, zetaInv_of_ne hw1, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have hre2 : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
  rw [hre2]
  have hζ := hC₃b (w + (((2 : ℝ) : ℂ) + y * I)) (by rw [hre]; linarith)
  have hdiff : ‖(riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)))⁻¹ - (riemannZeta w)⁻¹‖ ≤
      C₃ + ‖(riemannZeta w)⁻¹‖ := (norm_sub_le _ _).trans (by gcongr)
  calc ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ * X ^ (2 : ℝ) *
        ‖(riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)))⁻¹ - (riemannZeta w)⁻¹‖
      ≤ ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ * X ^ (2 : ℝ) * (C₃ + ‖(riemannZeta w)⁻¹‖) := by
        gcongr
    _ = X ^ (2 : ℝ) * (C₃ + ‖(riemannZeta w)⁻¹‖) * ‖Complex.Gamma (((2 : ℝ) : ℂ) + y * I)‖ := by
        ring

/-- 왼쪽 세로선 `Re z = -ε/2` 위의 상계. -/
theorem norm_shiftKernel_left_le {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    {w : ℂ} (hw : w.re = 1 / 2 + ε) {B₁ B₂ : ℝ}
    (hB₁ : ∀ s : ℂ, s.re = 1 / 2 + ε / 2 → ‖(riemannZeta s)⁻¹‖ ≤ B₁ * (1 + |s.im|) ^ (1 / 8 : ℝ))
    (hB₂ : ∀ s : ℂ, s.re = 1 / 2 + ε → ‖(riemannZeta s)⁻¹‖ ≤ B₂ * (1 + |s.im|) ^ (1 / 8 : ℝ))
    (y : ℝ) :
    ‖shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)‖ ≤
      X ^ (-ε / 2) * (B₁ + B₂) * (1 + |w.im|) ^ (1 / 8 : ℝ) *
        (‖Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)‖ * (1 + |y|)) := by
  have hw1 := re_lt_one_of_shift hε' hw
  have hB₁0 : 0 ≤ B₁ := by
    have h := (norm_nonneg _).trans (hB₁ ((1 / 2 + ε / 2 : ℝ) : ℂ) (by simp))
    have hp : 0 < (1 + |(((1 / 2 + ε / 2 : ℝ) : ℂ)).im|) ^ (1 / 8 : ℝ) := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  have hB₂0 : 0 ≤ B₂ := by
    have h := (norm_nonneg _).trans (hB₂ ((1 / 2 + ε : ℝ) : ℂ) (by simp))
    have hp : 0 < (1 + |(((1 / 2 + ε : ℝ) : ℂ)).im|) ^ (1 / 8 : ℝ) := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  have hz0 : ((-ε / 2 : ℝ) : ℂ) + y * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hsre : (w + (((-ε / 2 : ℝ) : ℂ) + y * I)).re = 1 / 2 + ε / 2 := by simp [hw]; ring
  have hsim : (w + (((-ε / 2 : ℝ) : ℂ) + y * I)).im = w.im + y := by simp
  have hwz : w + (((-ε / 2 : ℝ) : ℂ) + y * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre, Complex.one_re] at this
    linarith
  rw [shiftKernel_of_ne hz0, zetaInv_of_ne hwz, zetaInv_of_ne hw1, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have hre2 : (((-ε / 2 : ℝ) : ℂ) + y * I).re = -ε / 2 := by simp
  rw [hre2]
  set P := (1 + |w.im|) ^ (1 / 8 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hy1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have h1 : ‖(riemannZeta (w + (((-ε / 2 : ℝ) : ℂ) + y * I)))⁻¹‖ ≤ B₁ * (P * (1 + |y|)) := by
    have h := hB₁ _ hsre
    rw [hsim] at h
    calc ‖(riemannZeta (w + (((-ε / 2 : ℝ) : ℂ) + y * I)))⁻¹‖
        ≤ B₁ * (1 + |w.im + y|) ^ (1 / 8 : ℝ) := h
      _ ≤ B₁ * (P * (1 + |y|)) := by
          gcongr
          exact one_add_abs_add_rpow_le w.im y
  have h2 : ‖(riemannZeta w)⁻¹‖ ≤ B₂ * (P * (1 + |y|)) := by
    calc ‖(riemannZeta w)⁻¹‖ ≤ B₂ * P := hB₂ w hw
      _ ≤ B₂ * (P * (1 + |y|)) := by
          gcongr
          exact le_mul_of_one_le_right hP0 hy1
  have hdiff : ‖(riemannZeta (w + (((-ε / 2 : ℝ) : ℂ) + y * I)))⁻¹ - (riemannZeta w)⁻¹‖ ≤
      (B₁ + B₂) * P * (1 + |y|) := by
    calc _ ≤ ‖(riemannZeta (w + (((-ε / 2 : ℝ) : ℂ) + y * I)))⁻¹‖ + ‖(riemannZeta w)⁻¹‖ :=
          norm_sub_le _ _
      _ ≤ B₁ * (P * (1 + |y|)) + B₂ * (P * (1 + |y|)) := add_le_add h1 h2
      _ = (B₁ + B₂) * P * (1 + |y|) := by ring
  calc ‖Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)‖ * X ^ (-ε / 2) *
        ‖(riemannZeta (w + (((-ε / 2 : ℝ) : ℂ) + y * I)))⁻¹ - (riemannZeta w)⁻¹‖
      ≤ ‖Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)‖ * X ^ (-ε / 2) *
          ((B₁ + B₂) * P * (1 + |y|)) := by gcongr
    _ = X ^ (-ε / 2) * (B₁ + B₂) * P *
          (‖Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)‖ * (1 + |y|)) := by ring

theorem integrable_Gamma_left_mul {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    Integrable (fun y : ℝ => ‖Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)‖ * (1 + |y|)) := by
  have hcont : Continuous (fun y : ℝ => Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hd : DifferentiableAt ℂ Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have h := congrArg Complex.re hm
      simp at h
      rcases m with _ | m
      · simp at h
        linarith
      · push_cast at h
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
    exact ContinuousAt.comp (g := Complex.Gamma) (f := fun y : ℝ => ((-ε / 2 : ℝ) : ℂ) + y * I)
      hd.continuousAt (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul
    (48 / (min |(-ε / 2 : ℝ)| 1 * min (1 + (-ε / 2 : ℝ)) 1))).mono'
    ((hcont.norm.mul (continuous_const.add continuous_abs))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_Gamma_line_mul_le (c := -ε / 2) (by linarith) (by linarith) (by linarith) y

theorem integrable_shiftKernel_left (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : w.re = 1 / 2 + ε) :
    Integrable (fun y : ℝ => shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)) := by
  have hw1 := re_lt_one_of_shift hε' hw
  have hwζ : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_rh hRH (by rw [hw]; linarith) hw1
  obtain ⟨B₁, hB₁, hB₁b⟩ := inv_zeta_line_bound_eighth hRH (σ := 1 / 2 + ε / 2) (by linarith)
    (by linarith)
  obtain ⟨B₂, hB₂, hB₂b⟩ := inv_zeta_line_bound_eighth hRH (σ := 1 / 2 + ε) (by linarith)
    (by linarith)
  have hcont : Continuous (fun y : ℝ => shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact ContinuousAt.comp (g := shiftKernel X w)
      (f := fun y : ℝ => ((-ε / 2 : ℝ) : ℂ) + y * I)
      (continuousAt_shiftKernel hRH hX hw1 hwζ (by simp [hw]; linarith) (by simp; linarith))
      (by fun_prop)
  refine ((integrable_Gamma_left_mul hε hε').const_mul
    (X ^ (-ε / 2) * (B₁ + B₂) * (1 + |w.im|) ^ (1 / 8 : ℝ))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  exact norm_shiftKernel_left_le hX hε hε' hw hB₁b hB₂b y

/-- 직사각형 코시 정리와 가로변의 `T^{-2}` 상계로 `∫ K(2+iy) dy = ∫ K(-ε/2+iy) dy`. -/
theorem integral_shiftKernel_shift (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 ≤ X) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : w.re = 1 / 2 + ε) :
    ∫ y : ℝ, shiftKernel X w (((2 : ℝ) : ℂ) + y * I) =
      ∫ y : ℝ, shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I) := by
  have hX0 : 0 < X := by linarith
  set c : ℝ := -ε / 2 with hc
  set F := shiftKernel X w with hF
  obtain ⟨K, hK⟩ := norm_shiftKernel_horizontal_le hRH hε hε' hX hw
  have hlim0 : Tendsto (fun T : ℝ => K / T ^ 2 * |2 - c|) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K)).div_atTop (tendsto_pow_atTop (two_ne_zero))
    simpa using h.mul_const |2 - c|
  have hT0 := abs_nonneg w.im
  have hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in c..2, F (x + ((-T : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|w.im| + 2)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by linarith)] at hx'
    exact hK T hT x hx'.1 hx'.2 (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
  have htop : Tendsto (fun T : ℝ => ∫ x : ℝ in c..2, F (x + (T : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|w.im| + 2)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le (by linarith)] at hx'
    exact hK T hT x hx'.1 hx'.2 T (abs_of_pos (by linarith))
  have hr : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, F (((2 : ℝ) : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, F (((2 : ℝ) : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral (integrable_shiftKernel_two hRH hX0 hε hε' hw)
      tendsto_neg_atTop_atBot tendsto_id
  have hl : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, F ((c : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, F ((c : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral (integrable_shiftKernel_left hRH hX0 hε hε' hw)
      tendsto_neg_atTop_atBot tendsto_id
  have hΦ := ((hbot.sub htop).add (hr.const_smul I)).sub (hl.const_smul I)
  have hΦ0 : Tendsto (fun T : ℝ => (∫ x : ℝ in c..2, F (x + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in c..2, F (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, F (((2 : ℝ) : ℂ) + y * I)) -
      I • (∫ y : ℝ in (-T)..T, F ((c : ℂ) + y * I))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with T
    exact (rect_shiftKernel_eq_zero hRH hX0 hε hε' hw (T := T)).symm
  have heq := tendsto_nhds_unique hΦ hΦ0
  have hI : I • ((∫ y : ℝ, F (((2 : ℝ) : ℂ) + y * I)) - ∫ y : ℝ, F ((c : ℂ) + y * I)) = 0 := by
    rw [smul_sub]
    simpa using heq
  rw [smul_eq_mul, mul_eq_zero] at hI
  rcases hI with h | h
  · exact absurd h Complex.I_ne_zero
  · exact sub_eq_zero.mp h

/-! ## 5. 등고선 이동 공식과 상계 -/

theorem integrable_Gamma_cpow_two {X : ℝ} (hX : 0 < X) :
    Integrable (fun y : ℝ => Complex.Gamma (((2 : ℝ) : ℂ) + y * I) *
      (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I)) := by
  have hcont : Continuous (fun y : ℝ => Complex.Gamma (((2 : ℝ) : ℂ) + y * I) *
      (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I)) :=
    continuous_Gamma_line_two.mul ((by fun_prop : Continuous fun y : ℝ =>
      ((2 : ℝ) : ℂ) + y * I).const_cpow (Or.inl (by exact_mod_cast hX.ne')))
  refine (integrable_Gamma_line_two.norm.const_mul (X ^ (2 : ℝ))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have hre2 : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
  rw [hre2, mul_comm]

theorem integrable_Gamma_cpow_inv_zeta_two {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : 0 ≤ w.re) :
    Integrable (fun y : ℝ => Complex.Gamma (((2 : ℝ) : ℂ) + y * I) *
      (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) * (riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)))⁻¹) := by
  obtain ⟨C₃, hC₃, hC₃b⟩ := inv_zeta_bounded_right_of_one 1 one_pos
  have hcont : Continuous (fun y : ℝ => (riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)))⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hre : 1 < (w + (((2 : ℝ) : ℂ) + y * I)).re := by simp; linarith
    have hne : w + (((2 : ℝ) : ℂ) + y * I) ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hre
      exact lt_irrefl _ hre
    have hz : riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re hre
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun y : ℝ => w + (((2 : ℝ) : ℂ) + y * I))
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).inv₀ hz
  refine ((integrable_Gamma_cpow_two hX).norm.const_mul C₃).mono'
    ((integrable_Gamma_cpow_two hX).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, mul_comm]
  gcongr
  exact hC₃b _ (by simp; linarith)

/-- **등고선 이동 공식.** 리만 가설 아래 `0 < ε ≤ 1/4`, `Re w = 1/2 + ε`, `X ≥ 1` 에서
`P_X(w) - e^{-1/X} ζ(w)⁻¹ = (1/2π) ∫ K(-ε/2 + iy) dy`. -/
theorem smoothMob_sub_eq_integral (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 ≤ X) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {w : ℂ} (hw : w.re = 1 / 2 + ε) :
    smoothMob X w - ((Real.exp (-(1 / X)) : ℝ) : ℂ) * (riemannZeta w)⁻¹ =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I) := by
  have hX0 : 0 < X := by linarith
  have hw1 := re_lt_one_of_shift hε' hw
  rw [← integral_shiftKernel_shift hRH hX hε hε' hw]
  have hK2 : ∀ y : ℝ, shiftKernel X w (((2 : ℝ) : ℂ) + y * I) =
      Complex.Gamma (((2 : ℝ) : ℂ) + y * I) * (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I) *
        (riemannZeta (w + (((2 : ℝ) : ℂ) + y * I)))⁻¹ -
      (riemannZeta w)⁻¹ * (Complex.Gamma (((2 : ℝ) : ℂ) + y * I) *
        (X : ℂ) ^ (((2 : ℝ) : ℂ) + y * I)) := by
    intro y
    have hz0 : ((2 : ℝ) : ℂ) + y * I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hre : (w + (((2 : ℝ) : ℂ) + y * I)).re = 5 / 2 + ε := by simp [hw]; ring
    have hwz : w + (((2 : ℝ) : ℂ) + y * I) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hre, Complex.one_re] at this
      linarith
    rw [shiftKernel_of_ne hz0, zetaInv_of_ne hwz, zetaInv_of_ne hw1]
    ring
  rw [integral_congr_ae (Eventually.of_forall hK2),
    integral_sub (integrable_Gamma_cpow_inv_zeta_two hX0 (by rw [hw]; linarith))
      ((integrable_Gamma_cpow_two hX0).const_mul _),
    integral_const_mul, smoothMob_eq_integral hX0 (by rw [hw]; linarith),
    exp_neg_inv_eq_integral hX0]
  ring

/-- **이동된 매끈한 뫼비우스 합의 상계.** 리만 가설 아래 `0 < ε ≤ 1/4` 이면 `K ≥ 0` 이 있어
`X ≥ 1`, `Re w = 1/2 + ε` 에서 `‖P_X(w) - ζ(w)⁻¹‖ ≤ K X^{-ε/2} (1 + |Im w|)^{1/8}`. -/
theorem norm_smoothMob_sub_inv_zeta_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → ∀ w : ℂ, w.re = 1 / 2 + ε →
      ‖smoothMob X w - (riemannZeta w)⁻¹‖ ≤ K * X ^ (-ε / 2) * (1 + |w.im|) ^ (1 / 8 : ℝ) := by
  obtain ⟨B₁, hB₁, hB₁b⟩ := inv_zeta_line_bound_eighth hRH (σ := 1 / 2 + ε / 2) (by linarith)
    (by linarith)
  obtain ⟨B₂, hB₂, hB₂b⟩ := inv_zeta_line_bound_eighth hRH (σ := 1 / 2 + ε) (by linarith)
    (by linarith)
  set Gi : ℝ := ∫ y : ℝ, ‖Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)‖ * (1 + |y|) with hGi
  have hGi0 : 0 ≤ Gi := integral_nonneg fun y => by positivity
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨(B₁ + B₂) * Gi / (2 * Real.pi) + B₂, by positivity, fun X hX w hw => ?_⟩
  have hX0 : 0 < X := by linarith
  set P : ℝ := (1 + |w.im|) ^ (1 / 8 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hXc : 0 ≤ X ^ (-ε / 2) := Real.rpow_nonneg hX0.le _
  set e : ℝ := Real.exp (-(1 / X)) with he
  have hsplit : smoothMob X w - (riemannZeta w)⁻¹ =
      (smoothMob X w - (e : ℂ) * (riemannZeta w)⁻¹) + ((e : ℂ) - 1) * (riemannZeta w)⁻¹ := by
    ring
  rw [hsplit, smoothMob_sub_eq_integral hRH hX hε hε' hw]
  have hcoef : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    have : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint : ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ, shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)‖ ≤
      1 / (2 * Real.pi) * (X ^ (-ε / 2) * (B₁ + B₂) * P * Gi) := by
    rw [norm_mul, hcoef]
    gcongr
    calc ‖∫ y : ℝ, shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)‖
        ≤ ∫ y : ℝ, ‖shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, X ^ (-ε / 2) * (B₁ + B₂) * P *
            (‖Complex.Gamma (((-ε / 2 : ℝ) : ℂ) + y * I)‖ * (1 + |y|)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
            ((integrable_Gamma_left_mul hε hε').const_mul _)
            (Eventually.of_forall fun y => norm_shiftKernel_left_le hX0 hε hε' hw hB₁b hB₂b y)
      _ = X ^ (-ε / 2) * (B₁ + B₂) * P * Gi := integral_const_mul _ _
  have he1 : ‖(e : ℂ) - 1‖ ≤ 1 / X := by
    have h1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by have := one_div_pos.mpr hX0; linarith)
    have h2 : -(1 / X) + 1 ≤ e := Real.add_one_le_exp _
    have : (e : ℂ) - 1 = ((e - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hXpow : 1 / X ≤ X ^ (-ε / 2) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hsecond : ‖((e : ℂ) - 1) * (riemannZeta w)⁻¹‖ ≤ X ^ (-ε / 2) * (B₂ * P) := by
    rw [norm_mul]
    exact mul_le_mul (he1.trans hXpow) (hB₂b w hw) (norm_nonneg _) hXc
  calc ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ, shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)) +
        ((e : ℂ) - 1) * (riemannZeta w)⁻¹‖
      ≤ ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, shiftKernel X w (((-ε / 2 : ℝ) : ℂ) + y * I)‖ +
        ‖((e : ℂ) - 1) * (riemannZeta w)⁻¹‖ := norm_add_le _ _
    _ ≤ 1 / (2 * Real.pi) * (X ^ (-ε / 2) * (B₁ + B₂) * P * Gi) +
        X ^ (-ε / 2) * (B₂ * P) := add_le_add hint hsecond
    _ = ((B₁ + B₂) * Gi / (2 * Real.pi) + B₂) * X ^ (-ε / 2) * P := by
        field_simp

end Gear.PD.Ch2.RH.ShiftedMobius

/-! ## 쓰인 공리 -/

