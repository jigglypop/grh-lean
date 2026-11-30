import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-!
# Gear Laplace–Mellin & Seam-Inversion Operators (Lean 4.35 Port)

Ported from `PrincipiaDiscreta` (`Ch2_EulerBorel`, `Ch2_GaussianTail`, `Ch2_SeamInversion`).
Provides:
1. Euler–Borel Gamma–Laplace power integrals (`integrableOn_pow_mul_exp_neg`,
   `integral_pow_mul_exp_neg`, `integrableOn_pow_mul_exp_neg_mul`, `gearLaplace_pow_real`).
2. Gaussian monomial exponential and arbitrary polynomial decay bounds
   (`gearGaussian_exp_bound`, `gearGaussian_poly_decay`).
3. Seam-inversion (`t ↦ (q t)⁻¹`) tail-doubling inequality (`gearSeam_inv_scale_tail_le`).
4. Exponential-decay Mellin holomorphicity and strip boundedness
   (`gearMellin_holomorphic_and_bounded_of_exp_decay`).

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.LaplaceMellin

open Complex Filter MeasureTheory Real Set Topology
open scoped Nat

/-! ## 1. Euler–Borel Laplace Power Integral (from `Ch2_EulerBorel` & `Ch2_SeamInversion`) -/

/-- `t ↦ t^n e^{-t}` is integrable on `(0, ∞)` (ported from `Ch2_EulerBorel`). -/
theorem integrableOn_pow_mul_exp_neg (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n + 1 : ℝ)) (by positivity)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  rw [show (n + 1 : ℝ) - 1 = (n : ℕ) by ring, Real.rpow_natCast, mul_comm]

/-- `∫_0^∞ t^n e^{-t} dt = n!` (ported from `Ch2_EulerBorel`). -/
theorem integral_pow_mul_exp_neg (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t) = (n ! : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (n + 1 : ℝ)) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  rw [show (n + 1 : ℝ) - 1 = (n : ℕ) by ring, Real.rpow_natCast, mul_comm]

/-- Scaled Euler–Borel integrability: `t ↦ t^k e^{-R t}` is integrable on `(0, ∞)` for `R > 0`. -/
theorem integrableOn_pow_mul_exp_neg_mul {R : ℝ} (hR : 0 < R) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-R * t)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun t : ℝ => (R * t) ^ k * Real.exp (-(R * t))) (Ioi 0) := by
    have h0 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => u ^ k * Real.exp (-u)) 0 hR).mpr (by simpa using integrableOn_pow_mul_exp_neg k)
    simpa [mul_zero] using h0
  have hscaled : IntegrableOn (fun t : ℝ => (R ^ k)⁻¹ * ((R * t) ^ k * Real.exp (-(R * t)))) (Ioi 0) :=
    hcomp.const_mul (R ^ k)⁻¹
  refine hscaled.congr_fun (fun t _ => ?_) measurableSet_Ioi
  have hRk : R ^ k ≠ 0 := pow_ne_zero k hR.ne'
  simp only [mul_pow, neg_mul]
  field_simp [hRk]

/-- Scaled Euler–Borel Laplace power integral via `Ch2_SeamInversion` dilation `u = R t`:
`∫_0^∞ t^k e^{-R t} dt = k! / R^{k+1}` for `R > 0`. -/
theorem gearLaplace_pow_real {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-R * t) = (k ! : ℝ) / R ^ (k + 1) := by
  have hRk : R ^ k ≠ 0 := pow_ne_zero k hR.ne'
  have hfun : EqOn (fun t : ℝ => t ^ k * Real.exp (-R * t))
      (fun t : ℝ => (R ^ k)⁻¹ * ((R * t) ^ k * Real.exp (-(R * t)))) (Ioi 0) := by
    intro t _
    simp only [mul_pow, neg_mul]
    field_simp [hRk]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ k * Real.exp (-u)) 0 hR
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hsub, integral_pow_mul_exp_neg k, pow_succ]
  field_simp [hR.ne', hRk]

/-! ## 2. Gaussian Monomial Exponential & Polynomial Decay (from `Ch2_GaussianTail`) -/

/-- Exponential majorant for Gaussian monomials `t^j e^{-π t^2}` (`j ∈ {0, 1}`, `t ≥ 0`):
`‖t^j e^{-π t^2}‖ ≤ 3 e^{-2t}`. -/
theorem gearGaussian_exp_bound (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖t ^ j.1 * Real.exp (-Real.pi * t ^ 2)‖ ≤ 3 * Real.exp (-t) ^ 2 := by
  have hnonneg : 0 ≤ t ^ j.1 * Real.exp (-Real.pi * t ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hj : t ^ j.1 ≤ t + 1 := by
    fin_cases j
    · simp; linarith
    · simp
  have hexp1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
  have hquad : 1 - 2 * t ≥ t + (-Real.pi * t ^ 2) := by
    have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  calc t ^ j.1 * Real.exp (-Real.pi * t ^ 2)
      ≤ Real.exp t * Real.exp (-Real.pi * t ^ 2) :=
        mul_le_mul_of_nonneg_right (hj.trans hexp1) (Real.exp_pos _).le
    _ = Real.exp (t + (-Real.pi * t ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (1 - 2 * t) := Real.exp_le_exp.mpr hquad
    _ = Real.exp 1 * Real.exp (-t) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ ≤ 3 * Real.exp (-t) ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-- Arbitrary polynomial decay bound for Gaussian monomials `t^j e^{-π t^2}` (`j ∈ {0, 1}`, `l > 0`):
`∃ C > 0, ∀ x > 0, |x^j e^{-π x^2}| ≤ C x^{-l}`. -/
theorem gearGaussian_poly_decay (j : Fin 2) {l : ℝ} (hl : 0 < l) :
    ∃ C > 0, ∀ x > 0, |x ^ j.1 * Real.exp (-Real.pi * x ^ 2)| ≤ C * x ^ (-l) := by
  refine ⟨3 * l ^ l, by positivity, fun x hx => ?_⟩
  have h1 : |x ^ j.1 * Real.exp (-Real.pi * x ^ 2)| ≤ 3 * Real.exp (-x) ^ 2 := by
    simpa [Real.norm_eq_abs] using gearGaussian_exp_bound j hx.le
  refine h1.trans ?_
  have hlog : Real.log (x / l) ≤ x / l := Real.log_le_self (div_pos hx hl).le
  have hlog_sub : Real.log x - Real.log l ≤ x / l := by
    rwa [Real.log_div hx.ne' hl.ne'] at hlog
  have hmul : l * (Real.log x - Real.log l) ≤ x := by
    have := mul_le_mul_of_nonneg_left hlog_sub hl.le
    rwa [mul_div_cancel₀ _ hl.ne'] at this
  have hle_exp : l * Real.log x - 2 * x ≤ l * Real.log l := by linarith
  have hposL : 0 < 3 * Real.exp (-x) ^ 2 := by positivity
  have hposR : 0 < 3 * l ^ l * x ^ (-l) := by positivity
  rw [← Real.log_le_log_iff hposL hposR]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hl, Real.log_rpow hx]
  push_cast
  linarith

/-! ## 3. Seam-Inversion Tail-Doubling Inequality (`t ↦ (q t)⁻¹`, from `Ch2_SeamInversion`) -/

/-- Seam-inversion tail doubling (`Ch2_SeamInversion` scaled involution `t ↦ (q t)⁻¹`):
if `g : ℝ → ℝ` is nonnegative on `(0, ∞)` and satisfies the self-dual seam symmetry
`√q * t * g t = g (q * t)⁻¹` for `t > 0`, with `0 < q ≤ T^2` and `0 < T`, then
`∫_0^∞ g(t) / √t dt ≤ 2 * ∫_{T⁻¹}^∞ g(t) / √t dt`. -/
theorem gearSeam_inv_scale_tail_le {g : ℝ → ℝ} {q T : ℝ}
    (hq : 0 < q) (hT : 0 < T) (hqT : q ≤ T ^ 2)
    (hg_nonneg : ∀ t > 0, 0 ≤ g t)
    (hsym : ∀ t > 0, Real.sqrt q * t * g t = g (q * t)⁻¹) :
    ∫ t in Ioi (0 : ℝ), g t / Real.sqrt t ≤ 2 * ∫ t in Ioi T⁻¹, g t / Real.sqrt t := by
  by_cases hi : IntegrableOn (fun t : ℝ => g t / Real.sqrt t) (Ioi 0)
  · have hTinv_pos : 0 < T⁻¹ := inv_pos.mpr hT
    have hsub_Ioi : Ioi T⁻¹ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hTinv_pos.le
    have hi_tail : IntegrableOn (fun t : ℝ => g t / Real.sqrt t) (Ioi T⁻¹) :=
      hi.mono_set hsub_Ioi
    have hsplit : (∫ t in Ioi (0 : ℝ), g t / Real.sqrt t) -
        (∫ t in Ioi T⁻¹, g t / Real.sqrt t) =
        ∫ t in Ioo (0 : ℝ) T⁻¹, g t / Real.sqrt t := by
      rw [← setIntegral_sdiff measurableSet_Ioi hi hsub_Ioi, Ioi_sdiff_Ioi,
          integral_Ioc_eq_integral_Ioo]
    rw [two_mul, ← sub_le_iff_le_add, hsplit]
    let invMap : ℝ → ℝ := fun t => (q * t)⁻¹
    have himg : invMap '' Ioo (0 : ℝ) T⁻¹ ⊆ Ioi T⁻¹ := by
      rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
      simp only [invMap, mem_Ioi]
      have hqt_pos : 0 < q * t := mul_pos hq ht0
      have hqt_lt : q * t < T := by
        calc q * t < q * T⁻¹ := mul_lt_mul_of_pos_left htT hq
          _ ≤ T ^ 2 * T⁻¹ := mul_le_mul_of_nonneg_right hqT hTinv_pos.le
          _ = T := by field_simp [hT.ne']
      exact (inv_lt_inv₀ hT hqt_pos).mpr hqt_lt
    have hinj : Set.InjOn invMap (Ioo 0 T⁻¹) := fun a ha b hb hab => by
      have h1 : q * a = q * b := inv_injective hab
      exact mul_left_cancel₀ hq.ne' h1
    have hderiv' : ∀ t ∈ Ioo (0 : ℝ) T⁻¹,
        HasDerivWithinAt invMap (-q / (q * t) ^ 2) (Ioo 0 T⁻¹) t := by
      intro t ht
      have hqt0 : q * t ≠ 0 := (mul_pos hq ht.1).ne'
      have hd := ((hasDerivAt_const_mul q).hasDerivWithinAt (s := Ioo 0 T⁻¹)).fun_inv hqt0
      convert hd using 1
    have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv' hinj (fun u : ℝ => g u / Real.sqrt u)
    have hpoint : EqOn (fun t : ℝ => g t / Real.sqrt t)
        (fun t : ℝ => |-q / (q * t) ^ 2| • (g (invMap t) / Real.sqrt (invMap t))) (Ioo 0 T⁻¹) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hqt0 : 0 < q * t := mul_pos hq ht0
      simp only [smul_eq_mul, invMap]
      rw [← hsym t ht0, abs_div, abs_neg, abs_of_pos hq, abs_of_pos (pow_pos hqt0 2),
          Real.sqrt_inv, Real.sqrt_mul hq.le]
      have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      have hsq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
      have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      field_simp [hq.ne', ht0.ne', hsq, hst]
      rw [hsq_sq, hst_sq]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpoint, ← hchange]
    refine setIntegral_mono_set hi_tail ?_ (Eventually.of_forall himg)
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      div_nonneg (hg_nonneg u (hTinv_pos.trans hu)) (Real.sqrt_nonneg u)
  · rw [integral_undef hi]
    refine mul_nonneg (by norm_num) ?_
    exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      div_nonneg (hg_nonneg t ((inv_pos.mpr hT).trans ht)) (Real.sqrt_nonneg t)

/-! ## 4. Exponential-Decay Mellin Holomorphicity & Vertical Strip Bound -/

/-- If `f : ℝ → ℂ` is AE-strongly measurable with exponential decay `‖f t‖ ≤ D e^{-t}` for `t > 0`,
then `mellin f` is holomorphic on `Re s > 0` and uniformly bounded on the strip `1/2 ≤ Re s ≤ 2`. -/
theorem gearMellin_holomorphic_and_bounded_of_exp_decay {D : ℝ} {f : ℝ → ℂ}
    (hb : ∀ {t : ℝ}, 0 < t → ‖f t‖ ≤ D * Real.exp (-t))
    (hm : AEStronglyMeasurable f) :
    DifferentiableOn ℂ (mellin f) {z | 0 < z.re} ∧
      ∃ G, ∀ z, z.re ∈ Icc (2⁻¹ : ℝ) 2 → ‖mellin f z‖ ≤ G := by
  have hO0 : f =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|D|, mem_inf_of_right fun t (ht : 0 < t) => ?_⟩
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    calc ‖f t‖ ≤ D * Real.exp (-t) := hb ht
      _ ≤ |D| * 1 := by
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_le_mul (le_abs_self D) hexp (Real.exp_pos _).le (abs_nonneg D)
      _ = |D| := mul_one _
  have hOinf : f =O[atTop] fun t : ℝ => Real.exp (-1 * t) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|D|, Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩⟩
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [neg_one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hb ht0).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)
  have hloc : LocallyIntegrableOn f (Ioi 0) := by
    intro t _
    refine (volume.finiteAt_nhdsWithin t (Ioi 0)).integrableAtFilter
      ⟨⊤, Filter.univ_mem, hm.mono_measure Measure.restrict_le_self⟩ ?_
    refine ⟨|D|, Filter.eventually_map.mpr (Filter.mem_inf_of_right fun u (hu : 0 < u) => ?_)⟩
    calc ‖f u‖ ≤ D * Real.exp (-u) := hb hu
      _ ≤ |D| * 1 := mul_le_mul (le_abs_self D) (Real.exp_le_one_iff.mpr (by linarith))
          (Real.exp_pos _).le (abs_nonneg D)
      _ = |D| := mul_one _
  have hconv : ∀ s : ℂ, 0 < s.re → MellinConvergent f s := fun s hs =>
    mellinConvergent_of_isBigO_rpow_exp one_pos hloc hOinf hO0 (by simpa using hs)
  refine ⟨fun z hz =>
    (mellin_differentiableAt_of_isBigO_rpow_exp one_pos hloc hOinf hO0
      (by simpa using hz)).differentiableWithinAt,
    ∫ t in Ioi (0 : ℝ), ‖((t : ℂ) ^ ((2⁻¹ : ℂ) - 1) • f t, (t : ℂ) ^ ((2 : ℂ) - 1) • f t)‖,
    fun z hz => ?_⟩
  have hdom : IntegrableOn (fun t : ℝ =>
      ‖((t : ℂ) ^ ((2⁻¹ : ℂ) - 1) • f t, (t : ℂ) ^ ((2 : ℂ) - 1) • f t)‖) (Ioi 0) :=
    ((hconv (2⁻¹ : ℂ) (by norm_num)).prodMk (hconv (2 : ℂ) (by norm_num))).norm
  refine norm_integral_le_of_norm_le hdom
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := ht
  simp only [Prod.norm_def, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    Complex.sub_re, Complex.one_re]
  rcases le_total t 1 with ht1 | ht1
  · refine le_trans ?_ (le_max_left _ _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hre : ((2⁻¹ : ℂ)).re - 1 ≤ z.re - 1 := by
      have : ((2⁻¹ : ℂ)).re = 2⁻¹ := by norm_num
      linarith [hz.1]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hre
  · refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hre : z.re - 1 ≤ ((2 : ℂ)).re - 1 := by
      have : ((2 : ℂ)).re = 2 := by norm_num
      linarith [hz.2]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hre

/-! ## 5. Complex Laplace Dominance & Power Integral (`PolarLandau` Kernel) -/

/-- Exponential-dominance integrability for the shifted Laplace kernel `E(v) e^{(1 - s) v}`:
if `E : ℝ → ℝ` is measurable with `|E v| ≤ C e^v` for `v ≥ 0` and `2 < Re s`, then
`v ↦ E(v) e^{(1 - s) v}` is integrable on `(0, ∞)`. -/
theorem gearIntegrableOn_laplace_of_abs_le {E : ℝ → ℝ} {C : ℝ} {s : ℂ}
    (hm : Measurable E) (hE : ∀ v ≥ 0, |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ => (E v : ℂ) * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  have hneg : 2 - s.re < 0 := by linarith
  have hdom : IntegrableOn (fun v : ℝ => C * Real.exp ((2 - s.re) * v)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hneg 0).const_mul C
  refine hdom.mono' ?_ ?_
  · exact (Complex.measurable_ofReal.comp hm).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal))
      |>.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 ≤ v := le_of_lt hv
    have hre : ((1 - s) * (v : ℂ)).re = (1 - s.re) * v := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
    calc |E v| * Real.exp ((1 - s.re) * v)
        ≤ (C * Real.exp v) * Real.exp ((1 - s.re) * v) :=
          mul_le_mul_of_nonneg_right (hE v hv0) (Real.exp_pos _).le
      _ = C * Real.exp ((2 - s.re) * v) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Complex Laplace power integral by induction & integration by parts (`Ch2_EulerBorel` + `Ch3`):
for `s : ℂ` with `0 < s.re` and `k : ℕ`,
`∫_0^∞ t^k e^{-s t} dt = k! / s^{k + 1}`. -/
theorem gearLaplace_pow_complex {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ k * Complex.exp (-s * t) = (k ! : ℂ) / s ^ (k + 1) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hneg_re : (-s).re < 0 := by simpa using hs
  induction k with
  | zero =>
    simpa [pow_zero, pow_one, Nat.factorial_zero, neg_div] using
      integral_exp_mul_complex_Ioi hneg_re 0
  | succ k ih =>
    have hint_k : IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-s * t)) (Ioi 0) := by
      refine (integrableOn_pow_mul_exp_neg_mul hs k).mono' ?_ ?_
      · exact ((Complex.measurable_ofReal.pow_const k).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.measurable_ofReal))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
            Complex.norm_exp]
        have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
        rw [hre]
    have hint_succ : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (k + 1) * Complex.exp (-s * t)) (Ioi 0) := by
      refine (integrableOn_pow_mul_exp_neg_mul hs (k + 1)).mono' ?_ ?_
      · exact ((Complex.measurable_ofReal.pow_const (k + 1)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.measurable_ofReal))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
            Complex.norm_exp]
        have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
        rw [hre]
    let F : ℝ → ℂ := fun t => -((t : ℂ) ^ (k + 1) * Complex.exp (-s * t)) / s
    let F' : ℝ → ℂ := fun t =>
      (t : ℂ) ^ (k + 1) * Complex.exp (-s * t) -
        (((k + 1 : ℕ) : ℂ) / s) * ((t : ℂ) ^ k * Complex.exp (-s * t))
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
        simpa using (hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-s * (x : ℂ)))
          ((-s) * Complex.exp (-s * (t : ℂ))) t := by
        have hm : HasDerivAt (fun x : ℝ => -s * (x : ℂ)) (-s) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
        simpa [mul_comm] using hm.cexp
      have hprod := ((h1.mul h2).neg).div_const s
      convert hprod using 1
      simp only [F']
      field_simp [hs0]
      ring
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hnorm : Tendsto (fun t : ℝ => ‖F t‖) atTop (𝓝 0) := by
        have hpow : Tendsto (fun t : ℝ => (s.re * t) ^ (k + 1) * Real.exp (-(s.re * t))) atTop (𝓝 0) := by
          have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
          exact h0.comp (tendsto_id.const_mul_atTop hs)
        have hscaled : Tendsto (fun t : ℝ =>
            (‖s‖⁻¹ * (s.re ^ (k + 1))⁻¹) * ((s.re * t) ^ (k + 1) * Real.exp (-(s.re * t))))
            atTop (𝓝 0) := by
          simpa using hpow.const_mul (‖s‖⁻¹ * (s.re ^ (k + 1))⁻¹)
        refine hscaled.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp only [F, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht, Complex.norm_exp]
        have hre : (-s * (t : ℂ)).re = -(s.re * t) := by simp
        rw [hre, mul_pow]
        have hsre : s.re ^ (k + 1) ≠ 0 := pow_ne_zero _ hs.ne'
        have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
        field_simp [hsre, hsn]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hF'int : IntegrableOn F' (Ioi 0) :=
      hint_succ.sub (hint_k.const_mul (((k + 1 : ℕ) : ℂ) / s))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'int hlim
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsplit : ∫ t in Ioi (0 : ℝ), F' t =
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (k + 1) * Complex.exp (-s * t)) -
          (((k + 1 : ℕ) : ℂ) / s) * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (-s * t)) := by
      simp only [F']
      rw [integral_sub hint_succ (hint_k.const_mul _), integral_const_mul]
    rw [hsplit, ih] at hftc
    have heq : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (k + 1) * Complex.exp (-s * t) =
        (((k + 1 : ℕ) : ℂ) / s) * ((k ! : ℂ) / s ^ (k + 1)) := sub_eq_zero.mp hftc
    rw [heq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hs0]
    ring

/-! ## 6. Removable-Singularity Taylor Convergence, Half-Space Analytic Continuation & Landau Kernel -/

section LandauAnalytic

open Metric ProbabilityTheory ComplexOrder AnalyticOnNhd

/-- Removable singularity Taylor convergence on a disc: if `w ↦ (w - a) * Ψ w` is analytic on
`ball z ε`, with `z ≠ a` and `a, σ ∈ ball z ε`, then the Taylor series of `Ψ` at `z` converges at `σ`. -/
theorem gearSummable_taylor_of_removable {Ψ : ℂ → ℂ} {ε : ℝ} {a z : ℂ} (σ : ℂ)
    (hD : AnalyticOnNhd ℂ (fun w => (w - a) * Ψ w) (ball z ε))
    (hne : z ≠ a) (ha : a ∈ ball z ε) (hσ : σ ∈ ball z ε) :
    Summable fun k : ℕ => (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z :=
  (hasSum_taylorSeries_on_ball
    ((differentiableOn_dslope (isOpen_ball.mem_nhds ha)).2 hD.differentiableOn) hσ).summable.congr
    (by erw [(eqOn_dslope_sub_smul ..).iteratedDeriv_of_isOpen isOpen_ne · hne])

/-- Half-space meromorphic-to-analytic identity principle: if `Ψ` is meromorphic on `ℂ`,
`G` is analytic on `{z | a < z.re}`, and `Ψ` agrees with `G` on `{z | b < z.re}`, then
`Ψ =ᶠ[𝓝[≠] ρ] G` for every `ρ` with `a < ρ.re`. -/
theorem gearAnalytic_continuation_halfSpace {Ψ G : ℂ → ℂ} {a b : ℝ}
    (hM : Meromorphic Ψ) (hG : AnalyticOnNhd ℂ G {z : ℂ | a < z.re})
    (heq : ∀ z : ℂ, b < z.re → Ψ z = G z) {ρ : ℂ} (hρ : a < ρ.re) :
    Ψ =ᶠ[𝓝[≠] ρ] G := by
  let x0 : ℂ := ⟨max a b + 1, 0⟩
  have hx0_a : a < x0.re := by simp [x0]; linarith [le_max_left a b]
  have hx0_b : b < x0.re := by simp [x0]; linarith [le_max_right a b]
  have hzero_x0 : meromorphicOrderAt (fun z => Ψ z - G z) x0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    refine mem_nhdsWithin.2 ⟨{z : ℂ | b < z.re}, isOpen_lt continuous_const Complex.continuous_re, hx0_b, ?_⟩
    intro z hz
    simp [heq z hz.1]
  have hzero_ρ : meromorphicOrderAt (fun z => Ψ z - G z) ρ = ⊤ :=
    ((hM.meromorphicOn.fun_sub hG.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      (x := ρ) (convex_halfSpace_re_gt a).isPreconnected hρ hx0_a).mtr hzero_x0
  exact eventuallyEq_iff_sub.2 (meromorphicOrderAt_eq_top_iff.1 hzero_ρ)

/-- Shifted non-negative Laplace density and complex MGF identity:
under exponential dominance `|E v| ≤ C e^v` (`v ≥ 0`) and one-sided tail bound
`E v ≤ e^{(β - 1) v}` (`v ≥ Y`), the positive measure
`μ = (volume.restrict (Ioi 0)).withDensity (K e^{β v} - E(v) e^v).toNNReal`
(with `K = 1 ⊔ |C| * e^{2 Y}`) satisfies `s.re ∈ integrableExpSet (-|·|) μ` and
`complexMGF (-|·|) μ s = K / (s - β) - ∫_0^∞ E(v) e^{(1 - s) v} dv`
for every `s : ℂ` with `2 < s.re` and `β < s.re`. -/
theorem gearLaplace_shifted_measure_mgf {E : ℝ → ℝ} {C β Y : ℝ}
    (hm : Measurable E) (hC : ∀ v ≥ 0, |E v| ≤ C * Real.exp v)
    (hY : ∀ v, Y ≤ v → E v ≤ Real.exp ((β - 1) * v))
    (hβ : 0 < β) {s : ℂ} (hs2 : 2 < s.re) (hsβ : β < s.re) :
    let K : ℝ := 1 ⊔ |C| * Real.exp Y ^ 2
    let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
      fun v => (K * Real.exp (β * v) - E v * Real.exp v).toNNReal
    s.re ∈ integrableExpSet (-|·|) μ ∧
      complexMGF (-|·|) μ s =
        (K : ℂ) / (s - β) - ∫ v in Ioi (0 : ℝ), (E v : ℂ) * Complex.exp ((1 - s) * v) := by
  intro K μ
  have hw : (β - s).re < 0 := by simp; linarith
  have hi : IntegrableOn (fun v : ℝ => (K : ℂ) * Complex.exp ((β - s) * v)) (Ioi 0) :=
    (@integrableOn_exp_mul_complex_Ioi (β - s) hw 0).const_mul K
  have hj : IntegrableOn (fun v : ℝ => (E v : ℂ) * Complex.exp ((1 - s) * v)) (Ioi 0) :=
    gearIntegrableOn_laplace_of_abs_le hm hC hs2
  have hnonneg : ∀ v : ℝ, 0 < v → 0 ≤ K * Real.exp (β * v) - E v * Real.exp v := by
    intro v hv
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKC : |C| * Real.exp Y ^ 2 ≤ K := le_max_right _ _
    rcases le_total Y v with hYv | hvY
    · have hEv : E v * Real.exp v ≤ Real.exp (β * v) := by
        calc E v * Real.exp v
            ≤ Real.exp ((β - 1) * v) * Real.exp v :=
              mul_le_mul_of_nonneg_right (hY v hYv) (Real.exp_pos _).le
          _ = Real.exp (β * v) := by rw [← Real.exp_add]; congr 1; ring
      have hKv : Real.exp (β * v) ≤ K * Real.exp (β * v) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hK1
      linarith
    · have hEv : E v * Real.exp v ≤ |C| * Real.exp Y ^ 2 := by
        have h1 : E v ≤ |C| * Real.exp v := (le_abs_self _).trans
          ((hC v hv.le).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
        have h2 : Real.exp v ≤ Real.exp Y := Real.exp_le_exp.mpr hvY
        calc E v * Real.exp v
            ≤ (|C| * Real.exp v) * Real.exp v :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = |C| * Real.exp v ^ 2 := by ring
          _ ≤ |C| * Real.exp Y ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
              nlinarith [Real.exp_pos v, Real.exp_pos Y]
      have h1_le_exp : 1 ≤ Real.exp (β * v) := Real.one_le_exp (mul_nonneg hβ.le hv.le)
      have hK_nonneg : 0 ≤ K := by linarith
      nlinarith
  have hpoint : ∀ᵐ v ∂volume.restrict (Ioi 0),
      (((K * Real.exp (β * v) - E v * Real.exp v).toNNReal : ℝ) : ℂ) *
          Complex.exp (s * -|(v : ℝ)|) =
        (K : ℂ) * Complex.exp ((β - s) * v) - (E v : ℂ) * Complex.exp ((1 - s) * v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [Real.coe_toNNReal _ (hnonneg v hv0), abs_of_pos hv0]
    push_cast
    rw [sub_mul]
    congr 1
    · rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    · rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
  have hmeas_dens : Measurable fun v : ℝ =>
      (K * Real.exp (β * v) - E v * Real.exp v).toNNReal := by
    fun_prop
  have hint_wd : Integrable (fun v : ℝ => Complex.exp (s * (-|v| : ℝ))) μ := by
    rw [integrable_withDensity_iff_integrable_coe_smul hmeas_dens]
    refine (hi.sub hj).congr ?_
    filter_upwards [hpoint] with v hv
    simpa [smul_eq_mul] using hv.symm
  have hmem : s.re ∈ integrableExpSet (-|·|) μ := by
    refine hint_wd.norm.congr ?_
    filter_upwards with v
    simp [Complex.norm_exp]
  have hmgf : complexMGF (-|·|) μ s =
      (K : ℂ) / (s - β) - ∫ v in Ioi (0 : ℝ), (E v : ℂ) * Complex.exp ((1 - s) * v) := by
    change ∫ v, Complex.exp (s * (-|v| : ℝ)) ∂μ = _
    rw [integral_withDensity_eq_integral_smul hmeas_dens]
    have hcongr : ∫ v in Ioi (0 : ℝ),
        (K * Real.exp (β * v) - E v * Real.exp v).toNNReal •
          Complex.exp (s * (-|v| : ℝ)) =
        ∫ v in Ioi (0 : ℝ),
          ((K : ℂ) * Complex.exp ((β - s) * v) - (E v : ℂ) * Complex.exp ((1 - s) * v)) :=
      integral_congr_ae (by
        filter_upwards [hpoint] with v hv
        simpa [NNReal.smul_def, Complex.real_smul] using hv)
    rw [hcongr, integral_sub hi hj, integral_const_mul, integral_exp_mul_complex_Ioi hw 0]
    have hsβ0 : s - (β : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hβs0 : (β : ℂ) - s ≠ 0 := by
      intro h
      apply hsβ0
      linear_combination -h
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hsβ0, hβs0]
    ring
  exact ⟨hmem, hmgf⟩

/-- **Gear–Landau Analytic Continuation Theorem** (`PolarLandau` core engine):
if `E : ℝ → ℝ` is measurable with `|E v| ≤ C e^v` (`v ≥ 0`), its shifted Laplace transform
`∫_0^∞ E(v) e^{(1 - s) v} dv` (`Re s > 2`) continues to a meromorphic `Φ` with residues `r(ρ)` in
`Re ρ > 0`, `Re r(x) ≥ 0` for real `x > β > 0`, and `E(v) ≤ e^{(β - 1) v}` eventually, then
`r(ρ) = 0` for every `ρ` with `β < Re ρ`. -/
theorem gearLandau_residue_eq_zero {E : ℝ → ℝ} {r : ℂ → ℂ} {C : ℝ} {Φ : ℂ → ℂ}
    (hm : Measurable E) (hM : Meromorphic Φ)
    (hC : ∀ v ≥ 0, |E v| ≤ C * Real.exp v)
    (hΦ : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), (E v : ℂ) * Complex.exp ((1 - s) * v))
    (hr_lim : ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z => (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ)))
    {β : ℝ} (hβ : 0 < β) (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hw
  let K : ℝ := 1 ⊔ |C| * Real.exp Y ^ 2
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
    fun v => (K * Real.exp (β * v) - E v * Real.exp v).toNNReal
  let S := integrableExpSet (-|·|) μ
  let Ψ : ℂ → ℂ := fun s => (K : ℂ) / (s - β) - Φ s
  have he : ∀ s : ℂ, 2 < s.re → β < s.re → s.re ∈ S ∧ complexMGF (-|·|) μ s = Ψ s := by
    intro s hs2 hsβ
    obtain ⟨hmem, hmgf⟩ := gearLaplace_shifted_measure_mgf hm hC hY hβ hs2 hsβ
    exact ⟨hmem, by rw [hmgf, ← hΦ s hs2]⟩
  have hH : ∀ ρ' : ℂ, β < ρ'.re →
      Tendsto (fun z => (z - ρ') * Ψ z) (𝓝[≠] ρ') (𝓝 (-r ρ')) := by
    intro ρ' hρ'
    have hρ'ne : ρ' ≠ (β : ℂ) := by
      intro h; rw [h, Complex.ofReal_re] at hρ'; exact lt_irrefl _ hρ'
    have h1 : Tendsto (fun z : ℂ => (z - ρ') * ((K : ℂ) / (z - β))) (𝓝[≠] ρ') (𝓝 0) := by
      have hc : ContinuousWithinAt (fun z : ℂ => (z - ρ') * ((K : ℂ) / (z - β))) {ρ'}ᶜ ρ' := by
        fun_prop (disch := simp [sub_ne_zero.mpr hρ'ne])
      simpa using hc.tendsto
    have h2 := h1.sub (hr_lim ρ' (hβ.trans hρ'))
    rw [zero_sub] at h2
    exact h2.congr fun z => (mul_sub _ _ _).symm
  have hS_bdd : BddAbove (insert β Sᶜ) := by
    refine ⟨max 2 β + 1, ?_⟩
    rintro x (hx | hx)
    · rw [hx]
      linarith [le_max_right (2 : ℝ) β]
    · by_contra hgt
      push Not at hgt
      have hx2 : 2 < (x : ℂ).re := by simp; linarith [le_max_left (2 : ℝ) β]
      have hxβ : β < (x : ℂ).re := by simp; linarith [le_max_right (2 : ℝ) β]
      exact hx (by simpa using (he (x : ℂ) hx2 hxβ).1)
  obtain ⟨a, ha⟩ := exists_isLUB (Sᶜ.insert_nonempty β) hS_bdd
  have hA : Ioi a ⊆ interior S :=
    interior_maximal (fun x (hx : a < x) => by
      by_contra hnot
      exact hx.not_ge (ha.1 (Or.inr hnot))) isOpen_Ioi
  have hT : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have hN : Meromorphic Ψ := fun _ => by fun_prop
  have hG : AnalyticOnNhd ℂ (complexMGF (-|·|) μ) {z : ℂ | a < z.re} :=
    analyticOnNhd_complexMGF.mono fun z hz => hA hz
  have hI : ∀ {ρ' : ℂ}, a < ρ'.re → Ψ =ᶠ[𝓝[≠] ρ'] complexMGF (-|·|) μ := fun hρ' =>
    gearAnalytic_continuation_halfSpace (b := max 2 β) hN hG
      (fun z hz => by
        have hz2 : 2 < z.re := by linarith [le_max_left (2 : ℝ) β]
        have hzβ : β < z.re := by linarith [le_max_right (2 : ℝ) β]
        exact (he z hz2 hzβ).2.symm) hρ'
  rcases (ha.1 (Or.inl rfl)).eq_or_lt with rfl | hp
  · have hlim1 : Tendsto (fun z => (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := hH ρ hρ
    have hlim2 : Tendsto (fun z => (z - ρ) * complexMGF (-|·|) μ z) (𝓝[≠] ρ) (𝓝 0) := by
      have hc : ContinuousAt (fun z => (z - ρ) * complexMGF (-|·|) μ z) ρ :=
        (continuousAt_id.sub continuousAt_const).mul (hG ρ hρ).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim1' : Tendsto (fun z => (z - ρ) * complexMGF (-|·|) μ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) :=
      hlim1.congr' (hI hρ).mul_left
    simpa using tendsto_nhds_unique hlim1' hlim2
  · have hJ : ∀ᶠ x : ℝ in 𝓝[>] a, Ψ =ᶠ[𝓝 (x : ℂ)] complexMGF (-|·|) μ :=
      (hT.eventually (hN a).eventually_analyticAt).mp
        (mem_inf_of_right fun x (hx : a < x) hB =>
          (hB.frequently_eq_iff_eventually_eq (hG x (by simpa using hx))).1
            (hI (by simpa using hx)).frequently)
    have hres_a : r a = 0 := by
      have hHa : Tendsto (fun z => (z - a) * Ψ z) (𝓝[≠] (a : ℂ)) (𝓝 (-r a)) :=
        hH a (by simpa using hp)
      have hge : (0 : ℂ) ≤ -r a := ge_of_tendsto (hHa.comp hT) (hJ.mp (mem_inf_of_right fun x hx hB => by
        simp [hB.self_of_nhds, complexMGF_ofReal, mul_nonneg, hx.out.le, mgf_nonneg]))
      have hre_nonpos : (r a).re ≤ 0 := by
        have h1 := hge.1
        simp at h1
        linarith
      have him_zero : (r a).im = 0 := by
        have h2 := hge.2
        simp at h2
        linarith
      have hre_nonneg : 0 ≤ (r a).re := hr a hp
      apply Complex.ext
      · simp only [Complex.zero_re]; linarith
      · simp only [Complex.zero_im]; exact him_zero
    have hcont : ContinuousWithinAt (fun z : ℂ => (z - a) * Ψ z) {(a : ℂ)}ᶜ (a : ℂ) := by
      simpa [ContinuousWithinAt, hres_a] using hH a (by simpa using hp)
    obtain ⟨ε, hε, hD⟩ :=
      (MeromorphicAt.analyticAt (by fun_prop) (continuousWithinAt_compl_self.1 hcont)).exists_ball_analyticOnNhd
    obtain ⟨z, hzJ, hza, hzg⟩ :=
      (hJ.and (Ioo_mem_nhdsGT (by linarith : a < ε / 2 + a))).exists
    obtain ⟨σ, hσ_mem, hσ_gt, hσ_lt⟩ :=
      ha.exists_between (max_lt hp (sub_left_lt_of_lt_add hzg))
    have hσ_notS : σ ∉ S := by
      rcases hσ_mem with hσβ | hnot
      · rw [hσβ] at hσ_gt
        exact (lt_irrefl β (lt_of_le_of_lt (le_max_left _ _) hσ_gt)).elim
      · exact hnot
    have h_int_pow : ∀ k : ℕ, Integrable (fun y : ℝ => (-|y|) ^ k * Real.exp (z * -|y|)) μ :=
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hA hza)
    have hdist_az : dist (a : ℂ) (z : ℂ) < ε / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hza)]
      linarith
    have hball_sub : ball (z : ℂ) (ε / 2) ⊆ ball (a : ℂ) ε :=
      ball_half_subset (z : ℂ) (by rwa [dist_comm] at hdist_az)
    have hdist_σz : dist (σ : ℂ) (z : ℂ) < ε / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hσ_lt hza))]
      linarith [le_max_right β (z - ε / 2)]
    have hzne : (z : ℂ) ≠ (a : ℂ) := by exact_mod_cast hza.ne'
    have hsum_C : Summable fun k : ℕ =>
        (k ! : ℂ)⁻¹ • ((σ : ℂ) - (z : ℂ)) ^ k • iteratedDeriv k Ψ (z : ℂ) :=
      gearSummable_taylor_of_removable (σ : ℂ) (hD.mono hball_sub) hzne
        (by simpa [mem_ball, dist_comm] using hdist_az)
        (by simpa [mem_ball] using hdist_σz)
    have hsum_R : Summable fun k : ℕ =>
        (((k ! : ℂ)⁻¹ • ((σ : ℂ) - (z : ℂ)) ^ k • iteratedDeriv k Ψ (z : ℂ)).re) :=
      hsum_C.mapL reCLM
    have hterm_eq : ∀ k : ℕ,
        ∫⁻ y, ‖((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|)‖ₑ ∂μ =
          ENNReal.ofReal (((k ! : ℂ)⁻¹ • ((σ : ℂ) - (z : ℂ)) ^ k • iteratedDeriv k Ψ (z : ℂ)).re) := by
      intro k
      rw [EventuallyEq.iteratedDeriv_eq k hzJ, iteratedDeriv_complexMGF (hA (by simpa using hza))]
      have hterm_int : Integrable (fun y : ℝ =>
          ((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|)) μ := by
        have h1 := (h_int_pow k).const_mul ((k ! : ℝ)⁻¹ * (σ - z) ^ k)
        refine h1.congr (Eventually.of_forall fun y => ?_)
        dsimp only; rw [mul_pow]; ring
      have hterm_nonneg : ∀ y : ℝ, 0 ≤ ((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|) := by
        intro y
        have hmul_nonneg : 0 ≤ (σ - z) * -|y| :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [lt_of_le_of_lt hσ_lt hza]) (neg_nonpos.mpr (abs_nonneg y))
        positivity
      rw [← ofReal_integral_norm_eq_lintegral_enorm hterm_int]
      congr 1
      have hnorm_eq : ∫ y, ‖((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|)‖ ∂μ =
          ∫ y, ((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y => Real.norm_of_nonneg (hterm_nonneg y))
      rw [hnorm_eq]
      have hC_eq : ((k ! : ℂ)⁻¹ • ((σ : ℂ) - (z : ℂ)) ^ k •
          ∫ y, ((-|y| : ℝ) : ℂ) ^ k * Complex.exp ((z : ℂ) * ((-|y| : ℝ) : ℂ)) ∂μ) =
          ↑(∫ y, ((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|) ∂μ) := by
        simp_rw [← integral_smul, smul_eq_mul]
        rw [show (↑(∫ y, ((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|) ∂μ) : ℂ) =
            Complex.ofRealCLM (∫ y, ((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|) ∂μ) from rfl,
          ← ContinuousLinearMap.integral_comp_comm _ hterm_int]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_neg,
          Complex.ofReal_exp, mul_pow]
        ring
      rw [hC_eq, Complex.ofReal_re]
    have hlint_lt : ∫⁻ y, ‖Real.exp (σ * -|y|)‖ₑ ∂μ < ⊤ := by
      have hmono : ∫⁻ y, ‖Real.exp (σ * -|y|)‖ₑ ∂μ ≤
          ∫⁻ y, ∑' k : ℕ, ‖((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|)‖ₑ ∂μ := by
        refine lintegral_mono fun y => ?_
        have hhas : HasSum (fun k : ℕ => ((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|))
            (Real.exp (σ * -|y|)) := by
          have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((σ - z) * -|y|)).mul_right
            (Real.exp (z * -|y|))
          rw [← Real.exp_eq_exp_ℝ] at h0
          have hsum_eq : Real.exp ((σ - z) * -|y|) * Real.exp (z * -|y|) = Real.exp (σ * -|y|) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsum_eq] at h0
          exact h0.congr_fun fun k => by simp [smul_eq_mul]
        rw [← hhas.tsum_eq]
        exact enorm_tsum_le_tsum_enorm
      refine lt_of_le_of_lt hmono ?_
      rw [lintegral_tsum (fun k => by fun_prop)]
      simp_rw [hterm_eq]
      exact hsum_R.tsum_ofReal_lt_top
    exact absurd ⟨by fun_prop, hlint_lt⟩ hσ_notS

end LandauAnalytic

end Gear.LaplaceMellin
