-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_BaezDuarte
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# 제2장: 임계대 안의 `ζ` 의 성장

이름공간은 `Gear.PD.Ch2.RH.ZetaGrowth` 이다.

* `inv_zeta_bounded_right_of_one`: `Re s ≥ 1 + δ` 에서 `‖ζ(s)⁻¹‖ ≤ C` (`ζ(s)⁻¹ = ∑ μ(n) n^{-s}`).
* `zeta_bounded_right_of_one`: `Re s ≥ 1 + δ` 에서 `‖ζ(s)‖ ≤ C`.
* `riemannZeta_conj`: `s ≠ 1` 에서 `ζ(s̄) = conj ζ(s)`.
* `truncZeta_eq`: `Re s > 0` 인 `s ∈ stripDomain` 와 `N ≥ 1` 에서
  `ζ(s) = ∑_{k ≤ N} k^{-s} + N^{1-s}/(s-1) - s ∫_{(N,∞)} {x} x^{-s-1} dx`.
* `zeta_poly_bound_in_strip`: `1/2 ≤ Re s ≤ 2`, `|Im s| ≥ 2` 에서 `‖ζ(s)‖ ≤ C |Im s|^{1/2}`.
* `norm_riemannZeta_le_left`: `1/4 ≤ Re s ≤ 1/2`, `|Im s| ≥ 2` 에서 `‖ζ(s)‖ ≤ 6 |Im s|`.
* `exists_log_on_ball`: 원판 위에서 영점이 없는 정칙함수 `f` 는 `f = e^{g}` 인 정칙함수 `g` 를 갖는다.
* `three_circles`: 아다마르 세 원 정리 (세 직선 정리를 `w ↦ c + e^{w}` 로 옮긴 꼴).
* `norm_sub_le_of_re_sub_le`: 중심 `c` 의 원판 위 보렐–카라테오도리 부등식.
* `exists_log_zeta_bound`: 리만 가설 아래 `1/2 + δ ≤ Re s ≤ 2`, `|Im s| ≥ 4` 에서
  `ζ(s) = e^{w}`, `‖w‖ ≤ λ log |Im s| + C`.
* `inv_zeta_growth_of_rh`: 리만 가설 아래 `1/2 + δ ≤ Re s ≤ 2`, `|Im s| ≥ 2` 에서
  `‖ζ(s)⁻¹‖ ≤ C |Im s|^{ε}`.
* `zeta_growth_of_rh`: 리만 가설 아래 `1/2 ≤ Re s ≤ 2`, `|Im s| ≥ 2` 에서
  `‖ζ(s)‖ ≤ C |Im s|^{ε}`.
-/
section

namespace Gear.PD.Ch2.RH.ZetaGrowth

open Gear.PD.Ch2.RH MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

/-! ## 1. `Re s ≥ 1 + δ` 에서 `ζ(s)`, `ζ(s)⁻¹` 의 유계성 -/

theorem inv_zeta_bounded_right_of_one (δ : ℝ) (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, 1 + δ ≤ s.re → ‖(riemannZeta s)⁻¹‖ ≤ C := by
  set σ₀ : ℂ := ((1 + δ : ℝ) : ℂ) with hσ₀def
  have hσ₀ : 1 < σ₀.re := by
    rw [hσ₀def, Complex.ofReal_re]
    linarith
  have hsum : Summable fun n => ‖LSeries.term 1 σ₀ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_one_iff.mpr hσ₀)
  refine ⟨∑' n, ‖LSeries.term 1 σ₀ n‖ + 1,
    add_pos_of_nonneg_of_pos (tsum_nonneg fun n => norm_nonneg _) one_pos, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hσs : σ₀.re ≤ s.re := by
    rw [hσ₀def, Complex.ofReal_re]
    exact hs
  have hterm : ∀ n,
      ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖
        ≤ ‖LSeries.term 1 σ₀ n‖ := fun n =>
    (LSeries.norm_term_le s (by
      rw [Pi.one_apply, norm_one, Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one)).trans
    (LSeries.norm_term_le_of_re_le_re 1 hσs n)
  have hμsum : Summable fun n =>
      ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsum
  have hinv : (riemannZeta s)⁻¹ =
      LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s := by
    have h := LSeries_one_mul_Lseries_moebius hs1
    rw [LSeries_one_eq_riemannZeta hs1] at h
    exact (eq_inv_of_mul_eq_one_right h).symm
  rw [hinv]
  calc ‖LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖
      ≤ ∑' n, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hμsum
    _ ≤ ∑' n, ‖LSeries.term 1 σ₀ n‖ := Summable.tsum_le_tsum hterm hμsum hsum
    _ ≤ ∑' n, ‖LSeries.term 1 σ₀ n‖ + 1 := le_add_of_nonneg_right zero_le_one

theorem zeta_bounded_right_of_one (δ : ℝ) (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, 1 + δ ≤ s.re → ‖riemannZeta s‖ ≤ C := by
  set σ₀ : ℂ := ((1 + δ : ℝ) : ℂ) with hσ₀def
  have hσ₀ : 1 < σ₀.re := by
    rw [hσ₀def, Complex.ofReal_re]
    linarith
  have hsum : Summable fun n => ‖LSeries.term 1 σ₀ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_one_iff.mpr hσ₀)
  refine ⟨∑' n, ‖LSeries.term 1 σ₀ n‖ + 1,
    add_pos_of_nonneg_of_pos (tsum_nonneg fun n => norm_nonneg _) one_pos, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hσs : σ₀.re ≤ s.re := by
    rw [hσ₀def, Complex.ofReal_re]
    exact hs
  have hterm : ∀ n, ‖LSeries.term 1 s n‖ ≤ ‖LSeries.term 1 σ₀ n‖ := fun n =>
    LSeries.norm_term_le_of_re_le_re 1 hσs n
  have hssum : Summable fun n => ‖LSeries.term 1 s n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsum
  rw [← LSeries_one_eq_riemannZeta hs1]
  calc ‖LSeries 1 s‖ ≤ ∑' n, ‖LSeries.term 1 s n‖ := norm_tsum_le_tsum_norm hssum
    _ ≤ ∑' n, ‖LSeries.term 1 σ₀ n‖ := Summable.tsum_le_tsum hterm hssum hsum
    _ ≤ ∑' n, ‖LSeries.term 1 σ₀ n‖ + 1 := le_add_of_nonneg_right zero_le_one

/-! ## 켤레 대칭 -/

theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  set U : Set ℂ := {1}ᶜ with hUdef
  have hUo : IsOpen U := isOpen_compl_singleton
  have hUc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hζ : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hF : DifferentiableOn ℂ (fun z => conj (riemannZeta (conj z))) U := by
    intro z hz
    have hz' : conj z ≠ 1 := fun h => hz (by simpa using congrArg conj h)
    have h1 := HasDerivAt.conj_conj (differentiableAt_riemannZeta hz').hasDerivAt
    rw [Complex.conj_conj] at h1
    exact h1.differentiableAt.differentiableWithinAt
  have hright : ∀ z : ℂ, 1 < z.re → conj (riemannZeta (conj z)) = riemannZeta z := by
    intro z hz
    have hz' : 1 < (conj z).re := by rwa [Complex.conj_re]
    rw [zeta_eq_tsum_one_div_nat_cpow hz', zeta_eq_tsum_one_div_nat_cpow hz, Complex.conj_tsum]
    congr 1
    funext n
    have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]
      exact Real.pi_pos.ne
    rw [map_div₀, map_one, Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]
  have hev : (fun z => conj (riemannZeta (conj z))) =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    exact Filter.eventually_of_mem (hopen.mem_nhds (by norm_num)) hright
  have h2 : (2 : ℂ) ∈ U := by
    rw [hUdef, Set.mem_compl_singleton_iff]
    norm_num
  have heq := (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hζ.analyticOnNhd hUo) hUc h2 hev hs
  have h3 := congrArg conj heq
  simp only [Complex.conj_conj] at h3
  exact h3

theorem norm_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    ‖riemannZeta (conj s)‖ = ‖riemannZeta s‖ := by
  rw [riemannZeta_conj hs, Complex.norm_conj]

/-! ## 2. 절단 표현 -/

/-- `∫_{(a, ∞)} x^{-s-1} {x} dx`. -/
noncomputable def fracInt (a : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi a, (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)

theorem measurable_fracIntegrand (s : ℂ) :
    Measurable fun x : ℝ => (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ) :=
  (Complex.continuous_ofReal.measurable.pow_const _).mul
    (Complex.continuous_ofReal.measurable.comp measurable_fract)

theorem norm_fracIntegrand_le (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)‖ ≤ x ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real,
    Real.norm_of_nonneg (Int.fract_nonneg x)]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  calc x ^ (-s.re - 1) * Int.fract x ≤ x ^ (-s.re - 1) * 1 :=
        mul_le_mul_of_nonneg_left (Int.fract_lt_one x).le (Real.rpow_nonneg hx.le _)
    _ = x ^ (-s.re - 1) := mul_one _

theorem integrableOn_fracIntegrand {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)) (Ioi a) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show -s.re - 1 < -1 by linarith) ha)
    (measurable_fracIntegrand s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_fracIntegrand_le s (ha.trans hx)

theorem norm_fracInt_le {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖fracInt a s‖ ≤ a ^ (-s.re) / s.re := by
  have h1 : ‖fracInt a s‖ ≤ ∫ x in Ioi a, x ^ (-s.re - 1) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (integrableOn_fracIntegrand hs ha).norm
      (integrableOn_Ioi_rpow_of_lt (show -s.re - 1 < -1 by linarith) ha) measurableSet_Ioi
      fun x hx => ?_
    exact norm_fracIntegrand_le s (ha.trans hx)
  rw [integral_Ioi_rpow_of_lt (show -s.re - 1 < -1 by linarith) ha] at h1
  have h2 : -s.re - 1 + 1 = -s.re := by ring
  rw [h2, neg_div_neg_eq] at h1
  exact h1

theorem fracInt_split {s : ℂ} (hs : 0 < s.re) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    fracInt a s
      = (∫ x in Ioc a b, (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)) + fracInt b s := by
  unfold fracInt
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((integrableOn_fracIntegrand hs ha).mono_set Set.Ioc_subset_Ioi_self)
    (integrableOn_fracIntegrand hs (ha.trans_le hab))]

theorem integral_Ioc_fracIntegrand {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    s * ∫ x in Ioc (N : ℝ) (N + 1), (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)
      = s * (((N : ℂ) + 1) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)
        + (N : ℂ) * (((N : ℂ) + 1) ^ (-s) - (N : ℂ) ^ (-s)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hae : ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioc (N : ℝ) (N + 1))),
      (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)
        = (x : ℂ) ^ (-s) - (N : ℂ) * (x : ℂ) ^ (-s - 1) := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({(N : ℝ) + 1} : Set ℝ) :=
      (Set.countable_singleton _).ae_notMem _
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with x hx1 hx
    have hx1' : x ≠ (N : ℝ) + 1 := hx1
    have hxlt : x < (N : ℝ) + 1 := lt_of_le_of_ne hx.2 hx1'
    have hfl : ⌊x⌋ = (N : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hx.1.le, hxlt⟩
    have hfr : Int.fract x = x - N := by
      rw [← Int.self_sub_floor, hfl]
      push_cast
      ring
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hN0.trans hx.1).ne'
    have hpow : (x : ℂ) ^ (-s - 1) * (x : ℂ) = (x : ℂ) ^ (-s) := by
      conv_rhs => rw [show -s = (-s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
    rw [hfr]
    push_cast
    rw [mul_sub, hpow]
    ring
  have hle : (N : ℝ) ≤ N + 1 := by linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc (N : ℝ) (N + 1) := Set.notMem_uIcc_of_lt hN0 (by linarith)
  rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_cpow (Or.inr h0))
      ((intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).const_mul _),
    intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨fun h => hs1 (by linear_combination -h), h0⟩),
    integral_cpow (Or.inr ⟨fun h => hs0 (by linear_combination -h), h0⟩)]
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [show -s + 1 = 1 - s by ring, show -s - 1 + 1 = -s by ring]
  push_cast
  field_simp
  ring

/-- `Z_N(s) = ∑_{k < N} (k+1)^{-s} + N^{1-s}/(s-1) - s ∫_{(N,∞)} {x} x^{-s-1} dx`. -/
noncomputable def truncZeta (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, ((k : ℂ) + 1) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) - s * fracInt N s

theorem truncZeta_succ {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    truncZeta (N + 1) s = truncZeta N s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit := fracInt_split hs hN0 (by linarith : (N : ℝ) ≤ N + 1)
  have hpiece := integral_Ioc_fracIntegrand hs hs1 N hN
  have hfr : s * fracInt ((N : ℝ) + 1) s
      = s * fracInt N s - s * ∫ x in Ioc (N : ℝ) (N + 1),
          (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ) := by
    rw [hsplit]
    ring
  have hN1 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hpow : ((N : ℂ) + 1) ^ (1 - s) = ((N : ℂ) + 1) * ((N : ℂ) + 1) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hN1, Complex.cpow_one]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hpowN : (N : ℂ) ^ (1 - s) = (N : ℂ) * (N : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hNc, Complex.cpow_one]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs1'' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  unfold truncZeta
  rw [Finset.sum_range_succ]
  have hcast : (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast, hfr, hpiece]
  push_cast
  rw [hpow, hpowN]
  field_simp
  ring

theorem truncZeta_one {s : ℂ} (hs : s ∈ stripDomain) : truncZeta 1 s = riemannZeta s := by
  have hs1 : s ≠ 1 := ne_one_of_mem_stripDomain hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_on_stripDomain hs, mellin_fracTail]
  unfold truncZeta fracInt
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Complex.one_cpow,
    Nat.cast_one]
  field_simp
  ring

theorem truncZeta_eq {s : ℂ} (hs : s ∈ stripDomain) (N : ℕ) (hN : 1 ≤ N) :
    truncZeta N s = riemannZeta s := by
  have hre : 0 < s.re := re_pos_of_mem_stripDomain hs
  have hs1 : s ≠ 1 := ne_one_of_mem_stripDomain hs
  induction N, hN using Nat.le_induction with
  | base => exact truncZeta_one hs
  | succ n hn ih => rw [truncZeta_succ hre hs1 n hn, ih]

/-! ## 3. 띠 안의 다항식 성장 -/

theorem sum_rpow_neg_half_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have key : ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
        ≤ 2 * Real.sqrt ((N : ℝ) + 1) - 2 * Real.sqrt N := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have ha2 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hb2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
      have ha0 : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hb0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      rw [inv_eq_one_div, div_le_iff₀ ha0]
      nlinarith [sq_nonneg (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ))]
    push_cast
    linarith

theorem norm_riemannZeta_le_of_two_le_im {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2)
    (ht : 2 ≤ s.im) : ‖riemannZeta s‖ ≤ 13 * Real.sqrt s.im := by
  set t := s.im with htdef
  set N : ℕ := ⌈t⌉₊ with hNdef
  have htN : t ≤ N := Nat.le_ceil t
  have hNt : (N : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by linarith
  have hσ : 0 < s.re := by linarith
  have hmem : s ∈ stripDomain := Or.inl (Or.inr ⟨hσ, show (0 : ℝ) < s.im by linarith⟩)
  rw [← truncZeta_eq hmem N hN1]
  unfold truncZeta
  -- the three terms
  have hS1 : ‖∑ k ∈ Finset.range N, ((k : ℂ) + 1) ^ (-s)‖ ≤ 2 * Real.sqrt N := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (sum_rpow_neg_half_le N))
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hk, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hS2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.sqrt N / 2 := by
    have hcast : (N : ℂ) = ((N : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    have hre : (1 - s).re = 1 - s.re := by simp
    rw [hre]
    have hnum : (N : ℝ) ^ (1 - s.re) ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    have hden : 2 ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero, abs_of_nonneg (by linarith)] at this
      linarith
    calc (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ Real.sqrt N / ‖s - 1‖ :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ Real.sqrt N / 2 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) two_pos hden
  have hS3 : ‖s * fracInt N s‖ ≤ 4 * Real.sqrt N := by
    have hns : ‖s‖ ≤ 2 * t := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hσ, abs_of_nonneg (by linarith)] at this
      linarith
    have hfi : ‖fracInt N s‖ ≤ 2 * (Real.sqrt N)⁻¹ := by
      refine (norm_fracInt_le hσ hN0).trans ?_
      have hpow : (N : ℝ) ^ (-s.re) ≤ (Real.sqrt N)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
      calc (N : ℝ) ^ (-s.re) / s.re ≤ (Real.sqrt N)⁻¹ / s.re :=
            div_le_div_of_nonneg_right hpow hσ.le
        _ ≤ (Real.sqrt N)⁻¹ / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h1
        _ = 2 * (Real.sqrt N)⁻¹ := by ring
    have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
    have htN' : t * (Real.sqrt N)⁻¹ ≤ Real.sqrt N := by
      rw [← div_eq_mul_inv, div_le_iff₀ hsq, Real.mul_self_sqrt hN0.le]
      exact htN
    rw [norm_mul]
    calc ‖s‖ * ‖fracInt N s‖ ≤ (2 * t) * (2 * (Real.sqrt N)⁻¹) :=
          mul_le_mul hns hfi (norm_nonneg _) (by linarith)
      _ = 4 * (t * (Real.sqrt N)⁻¹) := by ring
      _ ≤ 4 * Real.sqrt N := by linarith
  have hNsq : Real.sqrt N ≤ 2 * Real.sqrt t := by
    have hle : (N : ℝ) ≤ 4 * t := by linarith
    calc Real.sqrt N ≤ Real.sqrt (4 * t) := Real.sqrt_le_sqrt hle
      _ = 2 * Real.sqrt t := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  calc ‖∑ k ∈ Finset.range N, ((k : ℂ) + 1) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        - s * fracInt N s‖
      ≤ ‖∑ k ∈ Finset.range N, ((k : ℂ) + 1) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖
        + ‖s * fracInt N s‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 2 * Real.sqrt N + Real.sqrt N / 2 + 4 * Real.sqrt N := by linarith
    _ ≤ 13 * Real.sqrt t := by linarith

/-- **띠 안의 다항식 성장.** `1/2 ≤ Re s ≤ 2`, `|Im s| ≥ 2` 에서 `‖ζ(s)‖ ≤ C |Im s|^{1/2}`. -/
theorem zeta_poly_bound_in_strip :
    ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ (1 / 2 : ℝ) := by
  refine ⟨13, by norm_num, fun s h1 h2 ht => ?_⟩
  rw [← Real.sqrt_eq_rpow]
  rcases le_or_gt 0 s.im with him | him
  · rw [abs_of_nonneg him] at ht ⊢
    exact norm_riemannZeta_le_of_two_le_im h1 h2 ht
  · rw [abs_of_neg him] at ht ⊢
    have hs1 : s ≠ 1 := by
      intro h
      rw [h, Complex.one_im] at him
      exact lt_irrefl _ him
    rw [← norm_riemannZeta_conj hs1]
    have h := norm_riemannZeta_le_of_two_le_im (s := conj s) (by rwa [Complex.conj_re])
      (by rwa [Complex.conj_re]) (by rwa [Complex.conj_im])
    rwa [Complex.conj_im] at h

theorem zeta_sqrt_bound :
    ∃ A > 0, ∀ z : ℂ, 1 / 2 ≤ z.re → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ A * |z.im| ^ (1 / 2 : ℝ) := by
  obtain ⟨C₂, hC₂, h₂⟩ := zeta_poly_bound_in_strip
  obtain ⟨C₁, hC₁, h₁⟩ := zeta_bounded_right_of_one 1 one_pos
  refine ⟨C₂ + C₁, by positivity, fun z hre him => ?_⟩
  have hpow : 1 ≤ |z.im| ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  rcases le_or_gt z.re 2 with h | h
  · calc ‖riemannZeta z‖ ≤ C₂ * |z.im| ^ (1 / 2 : ℝ) := h₂ z hre h him
      _ ≤ (C₂ + C₁) * |z.im| ^ (1 / 2 : ℝ) := by gcongr; linarith
  · calc ‖riemannZeta z‖ ≤ C₁ := h₁ z (by linarith)
      _ ≤ C₁ * |z.im| ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hC₁.le hpow
      _ ≤ (C₂ + C₁) * |z.im| ^ (1 / 2 : ℝ) := by gcongr; linarith

/-- `1/4 ≤ Re s ≤ 1/2`, `|Im s| ≥ 2` 에서
`ζ(s) = 1 + 1/(s-1) - s ∫_{(1,∞)} {x} x^{-s-1} dx` 로부터 `‖ζ(s)‖ ≤ 6 |Im s|`. -/
theorem norm_riemannZeta_le_left {z : ℂ} (h1 : 1 / 4 ≤ z.re) (h2 : z.re ≤ 1 / 2)
    (ht : 2 ≤ |z.im|) : ‖riemannZeta z‖ ≤ 6 * |z.im| := by
  have hσ : 0 < z.re := by linarith
  have hmem : z ∈ stripDomain := Or.inl (Or.inl ⟨hσ, show z.re < 1 by linarith⟩)
  rw [← truncZeta_one hmem]
  unfold truncZeta
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Complex.one_cpow,
    Nat.cast_one]
  have hden : 2 ≤ ‖z - 1‖ := by
    have := Complex.abs_im_le_norm (z - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  have hS2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact div_le_div_of_nonneg_left zero_le_one two_pos hden
  have hnz : ‖z‖ ≤ 1 / 2 + |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hσ] at this
    linarith
  have hfi : ‖fracInt 1 z‖ ≤ 4 := by
    refine (norm_fracInt_le hσ one_pos).trans ?_
    rw [Real.one_rpow, div_le_iff₀ hσ]
    linarith
  have hS3 : ‖z * fracInt 1 z‖ ≤ 4 * (1 / 2 + |z.im|) := by
    rw [norm_mul]
    calc ‖z‖ * ‖fracInt 1 z‖ ≤ (1 / 2 + |z.im|) * 4 :=
          mul_le_mul hnz hfi (norm_nonneg _) (by positivity)
      _ = 4 * (1 / 2 + |z.im|) := by ring
  calc ‖1 + 1 / (z - 1) - z * fracInt 1 z‖
      ≤ ‖(1 : ℂ)‖ + ‖1 / (z - 1)‖ + ‖z * fracInt 1 z‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 1 + 1 / 2 + 4 * (1 / 2 + |z.im|) := by rw [norm_one]; linarith
    _ ≤ 6 * |z.im| := by linarith

/-! ## 4. 원판 위 정칙 로그, 세 원 정리, 보렐–카라테오도리 부등식 -/

theorem re_le_re_add_norm (z c : ℂ) : c.re - ‖z - c‖ ≤ z.re ∧ z.re ≤ c.re + ‖z - c‖ := by
  have h := Complex.abs_re_le_norm (z - c)
  rw [Complex.sub_re] at h
  constructor <;> linarith [neg_abs_le (z.re - c.re), le_abs_self (z.re - c.re)]

theorem abs_im_le_abs_im_add_norm (z c : ℂ) :
    |c.im| - ‖z - c‖ ≤ |z.im| ∧ |z.im| ≤ |c.im| + ‖z - c‖ := by
  have h := Complex.abs_im_le_norm (z - c)
  rw [Complex.sub_im] at h
  constructor
  · have := abs_sub_abs_le_abs_sub c.im z.im
    rw [abs_sub_comm] at this
    linarith
  · have := abs_sub_abs_le_abs_sub z.im c.im
    linarith

theorem norm_log_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  gcongr
  exact Complex.abs_arg_le_pi w

/-- 원판 위에서 영점이 없는 정칙함수 `f` 에 대해 `e^{g} = f`, `g(c) = Log f(c)` 인
정칙함수 `g`. -/
theorem exists_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hf0 : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧
      (∀ z ∈ Metric.ball c R, Complex.exp (g z) = f z) ∧ g c = Complex.log (f c) := by
  have hopen : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (Metric.ball c R) :=
    (hf.deriv hopen).div hf hf0
  obtain ⟨P, hP⟩ := hd.isExactOn_ball
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hq : ∀ z ∈ Metric.ball c R,
      HasDerivAt (fun w => f w * Complex.exp (-P w)) 0 z := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-P w))
        (Complex.exp (-P z) * -(deriv f z / f z)) z := (hP z hz).neg.cexp
    convert h1.mul h2 using 1
    field_simp [hf0 z hz]
    ring
  have hconst : ∀ z ∈ Metric.ball c R,
      f z * Complex.exp (-P z) = f c * Complex.exp (-P c) := fun z hz =>
    hopen.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun w hw => (hq w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hq w hw).deriv) hz hc
  have hPd : DifferentiableOn ℂ P (Metric.ball c R) := fun z hz =>
    (hP z hz).differentiableAt.differentiableWithinAt
  refine ⟨fun z => P z - P c + Complex.log (f c), (hPd.sub_const _).add_const _,
    fun z hz => ?_, by simp⟩
  have h := hconst z hz
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (hf0 c hc)]
  rw [Complex.exp_neg, Complex.exp_neg] at h
  have he1 := Complex.exp_ne_zero (P z)
  have he2 := Complex.exp_ne_zero (P c)
  field_simp at h ⊢
  linear_combination -h

open Complex.HadamardThreeLines in
/-- **아다마르 세 원 정리.** `r₁ ≤ ‖z - c‖ ≤ r₃` 에서
`θ = (log ‖z - c‖ - log r₁)/(log r₃ - log r₁)` 로 `‖g z‖ ≤ a^{1-θ} b^{θ}`. -/
theorem three_circles {g : ℂ → ℂ} {c : ℂ} {r₁ r₃ R a b : ℝ} (h₁ : 0 < r₁) (h₁₃ : r₁ < r₃)
    (h₃R : r₃ < R) (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (ha : ∀ z : ℂ, ‖z - c‖ = r₁ → ‖g z‖ ≤ a) (hb : ∀ z : ℂ, ‖z - c‖ ≤ r₃ → ‖g z‖ ≤ b)
    {z : ℂ} (hz₁ : r₁ ≤ ‖z - c‖) (hz₃ : ‖z - c‖ ≤ r₃) :
    ‖g z‖ ≤ a ^ (1 - (Real.log ‖z - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) *
      b ^ ((Real.log ‖z - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) := by
  have hr₃ : 0 < r₃ := h₁.trans h₁₃
  have hl : Real.log r₁ < Real.log r₃ := Real.log_lt_log h₁ h₁₃
  have hzc : z - c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz₁
    linarith
  have hexp : ∀ w : ℂ, ‖(c + Complex.exp w) - c‖ = Real.exp w.re := fun w => by
    rw [add_sub_cancel_left, Complex.norm_exp]
  have hdiff : ∀ w : ℂ, w.re ≤ Real.log r₃ →
      DifferentiableAt ℂ (fun w => g (c + Complex.exp w)) w := by
    intro w hw
    have hmem : c + Complex.exp w ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm, hexp]
      calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hw
        _ = r₃ := Real.exp_log hr₃
        _ < R := h₃R
    exact (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp w
      ((differentiableAt_const c).add Complex.differentiable_exp.differentiableAt)
  have key := norm_le_interp_of_mem_verticalClosedStrip'
    (f := fun w => g (c + Complex.exp w)) (z := Complex.log (z - c)) (a := a) (b := b) hl
    ?_ ?_ ?_ ?_ ?_
  · simpa only [Complex.exp_log hzc, add_sub_cancel, Complex.log_re] using key
  · show (Complex.log (z - c)).re ∈ Set.Icc (Real.log r₁) (Real.log r₃)
    rw [Complex.log_re]
    exact ⟨Real.log_le_log h₁ hz₁, Real.log_le_log (by linarith) hz₃⟩
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    have hw' : w ∈ verticalClosedStrip (Real.log r₁) (Real.log r₃) :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage continuous_re) hw
    exact (hdiff w hw'.2).differentiableWithinAt
  · refine ⟨b, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    apply hb
    rw [hexp]
    calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hw.2
      _ = r₃ := Real.exp_log hr₃
  · intro w hw
    apply ha
    rw [hexp, show w.re = Real.log r₁ from hw, Real.exp_log h₁]
  · intro w hw
    apply hb
    rw [hexp, show w.re = Real.log r₃ from hw, Real.exp_log hr₃]

/-- **보렐–카라테오도리 부등식.** `Re (g z - g c) ≤ M` 이면 `‖z - c‖ ≤ r < R` 에서
`‖g z - g c‖ ≤ 2 M r/(R - r)`. -/
theorem norm_sub_le_of_re_sub_le {g : ℂ → ℂ} {c : ℂ} {R r M : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hrR : r < R) (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hre : ∀ z ∈ Metric.ball c R, (g z).re - (g c).re ≤ M) {z : ℂ} (hz : ‖z - c‖ ≤ r) :
    ‖g z - g c‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := by linarith
  have hmaps : Set.MapsTo (fun w => c + w) (Metric.ball 0 R) (Metric.ball c R) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rwa [Metric.mem_ball, dist_zero_right] at hw
  have hfd : DifferentiableOn ℂ (fun w => g (c + w) - g c) (Metric.ball 0 R) :=
    (hg.comp (by fun_prop) hmaps).sub_const _
  have hf₁ : Set.MapsTo (fun w => g (c + w) - g c) (Metric.ball 0 R) {z | z.re ≤ M} := by
    intro w hw
    show (g (c + w) - g c).re ≤ M
    rw [Complex.sub_re]
    exact hre _ (hmaps hw)
  have hzR : z - c ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h := Complex.borelCaratheodory_zero hM hfd hf₁ hR hzR (by simp)
  simp only [add_sub_cancel] at h
  calc ‖g z - g c‖ ≤ 2 * M * ‖z - c‖ / (R - ‖z - c‖) := h
    _ ≤ 2 * M * r / (R - r) :=
      div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith)

theorem rpow_le_mul_add {θ μ : ℝ} (hθ : θ < 1) (hμ : 0 < μ) :
    ∃ Y > 0, ∀ y : ℝ, 1 ≤ y → y ^ θ ≤ μ * y + Y := by
  have h1θ : 0 < 1 - θ := by linarith
  have hY₀pos : 0 < μ ^ (-(1 - θ)⁻¹) := Real.rpow_pos_of_pos hμ _
  refine ⟨μ ^ (-(1 - θ)⁻¹), hY₀pos, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  rcases le_total y (μ ^ (-(1 - θ)⁻¹)) with h | h
  · have hyθ : y ^ θ ≤ y := by
      calc y ^ θ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy hθ.le
        _ = y := Real.rpow_one y
    have := mul_pos hμ hy0
    linarith
  · have hpow : (μ ^ (-(1 - θ)⁻¹)) ^ (θ - 1) = μ := by
      rw [← Real.rpow_mul hμ.le]
      have : -(1 - θ)⁻¹ * (θ - 1) = 1 := by
        field_simp
        ring
      rw [this, Real.rpow_one]
    have h2 : y ^ (θ - 1) ≤ (μ ^ (-(1 - θ)⁻¹)) ^ (θ - 1) :=
      Real.rpow_le_rpow_of_nonpos hY₀pos h (by linarith)
    rw [hpow] at h2
    have h3 : y ^ θ = y * y ^ (θ - 1) := by
      conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
      rw [Real.rpow_add hy0, Real.rpow_one]
    rw [h3]
    calc y * y ^ (θ - 1) ≤ y * μ := mul_le_mul_of_nonneg_left h2 hy0.le
      _ ≤ μ * y + μ ^ (-(1 - θ)⁻¹) := by linarith

theorem exists_bound_of_continuousAt_strip {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 2 ≤ |z.im| → |z.im| ≤ T → ContinuousAt f z) :
    ∃ C, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 2 ≤ |z.im| → |z.im| ≤ T → ‖f z‖ ≤ C := by
  set K : Set ℂ := {z | a ≤ z.re} ∩ {z | z.re ≤ b} ∩ {z | 2 ≤ |z.im|} ∩ {z | |z.im| ≤ T}
    with hK
  have hclosed : IsClosed K :=
    (((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re continuous_const)).inter
      (isClosed_le continuous_const continuous_im.abs)).inter
      (isClosed_le continuous_im.abs continuous_const)
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |a| + |b| + T)).subset ?_
    rintro z ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    change a ≤ z.re at h1
    change z.re ≤ b at h2
    change |z.im| ≤ T at h4
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ |a| + |b| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le a, abs_nonneg b]
      · linarith [le_abs_self b, abs_nonneg a]
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (fun z hz => by
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
    exact (hf z h1 h2 h3 h4).continuousWithinAt)
  exact ⟨C, fun z h1 h2 h3 h4 => hC z ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

theorem norm_le_of_exp_eq {w v : ℂ} {lam C X : ℝ} (hX : 0 < X) (hw : Complex.exp w = v)
    (hb : ‖w‖ ≤ lam * Real.log X + C) :
    ‖v‖ ≤ Real.exp C * X ^ lam ∧ ‖v⁻¹‖ ≤ Real.exp C * X ^ lam := by
  have hX' : Real.exp C * X ^ lam = Real.exp (lam * Real.log X + C) := by
    rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
    congr 1
    ring
  rw [hX', ← hw]
  constructor
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hb)
  · rw [← Complex.exp_neg, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr ((neg_le_abs w.re).trans ((Complex.abs_re_le_norm w).trans hb))

/-! ## 5. 리만 가설 아래 `Re s ≥ 1/2 + δ` 에서의 성장 -/

theorem riemannZeta_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [hre] at hs
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have := hRH s hz htriv hs1
  linarith

/-- 리만 가설 아래 `1/2 + δ ≤ Re s ≤ 2`, `|Im s| ≥ 4` 에서 `ζ(s) = e^{w}`,
`‖w‖ ≤ λ log |Im s| + C`. 중심 `2 + i Im s` 의 원판에서 보렐–카라테오도리 부등식과
세 원 정리를 쓴다. -/
theorem exists_log_zeta_bound (hRH : RiemannHypothesis) (δ lam : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → 4 ≤ |s.im| →
      ∃ w : ℂ, Complex.exp w = riemannZeta s ∧ ‖w‖ ≤ lam * Real.log |s.im| + C := by
  obtain ⟨C₁, hC₁, hζ₁⟩ := zeta_bounded_right_of_one 1 one_pos
  obtain ⟨C₄, hC₄, hζ₄⟩ := zeta_bounded_right_of_one (1 / 4) (by norm_num)
  obtain ⟨Ci, hCi, hζi⟩ := inv_zeta_bounded_right_of_one 1 one_pos
  obtain ⟨A, hA, hζA⟩ := zeta_sqrt_bound
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Ci⁻¹ := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; exact inv_pos.mpr hCi
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = |Real.log L| + |Real.log C₁| + Real.pi := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = |Real.log C₄| + |Real.log L| + 1 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = Kc + 4 * M₁ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |Real.log A| + |Real.log L| + 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 / 2 - δ / 4 := ⟨_, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ r₃ : ℝ, r₃ = 3 / 2 - δ / 2 := ⟨_, rfl⟩
  obtain ⟨θm, hθm⟩ : ∃ θm : ℝ, θm = (Real.log (3 / 2 - δ) - Real.log (1 / 2)) /
      (Real.log r₃ - Real.log (1 / 2)) := ⟨_, rfl⟩
  have hM₁pos : 0 < M₁ := by rw [hM₁]; positivity
  have hBpos : 0 < B := by rw [hB]; positivity
  have hKc1 : 1 ≤ Kc := by
    rw [hKc]
    linarith [Real.two_le_pi, abs_nonneg (Real.log L), abs_nonneg (Real.log C₁)]
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; linarith
  have hlog12 : Real.log (1 / 2) < Real.log r₃ := Real.log_lt_log (by norm_num) (by linarith)
  have hθm1 : θm < 1 := by
    rw [hθm, div_lt_one (by linarith)]
    have : Real.log (3 / 2 - δ) < Real.log r₃ := Real.log_lt_log (by linarith) (by linarith)
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = lam * δ / (6 * K₁) := ⟨_, rfl⟩
  have hμpos : 0 < μ := by rw [hμ]; positivity
  obtain ⟨Y, hYpos, hY⟩ := rpow_le_mul_add hθm1 hμpos
  refine ⟨μ * K₁ * (Kc + 12 * B / δ) + K₁ * Y + K₁, fun s hs1 hs2 hs4 => ?_⟩
  have hlogt : 0 ≤ Real.log |s.im| := Real.log_nonneg (by linarith)
  set c : ℂ := ⟨2, s.im⟩ with hc
  have hcre : c.re = 2 := rfl
  have hcim : c.im = s.im := rfl
  have hRpos : 0 < R := by rw [hR]; linarith
  -- 원판 위의 점
  have hball : ∀ z ∈ Metric.ball c R, 1 / 2 + δ / 4 < z.re ∧ 5 / 2 < |z.im| ∧
      |z.im| ≤ 2 * |s.im| ∧ z ≠ 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    obtain ⟨hre1, -⟩ := re_le_re_add_norm z c
    obtain ⟨him1, him2⟩ := abs_im_le_abs_im_add_norm z c
    rw [hcre] at hre1
    rw [hcim] at him1 him2
    refine ⟨by linarith, by linarith, by linarith, fun h => ?_⟩
    have hz0 : z.im = 0 := by rw [h, Complex.one_im]
    rw [hz0, abs_zero] at him1
    linarith
  have hζd : DifferentiableOn ℂ riemannZeta (Metric.ball c R) := fun z hz =>
    (differentiableAt_riemannZeta (hball z hz).2.2.2).differentiableWithinAt
  have hζ0 : ∀ z ∈ Metric.ball c R, riemannZeta z ≠ 0 := fun z hz =>
    riemannZeta_ne_zero_of_rh hRH (by linarith [(hball z hz).1]) (hball z hz).2.2.2
  obtain ⟨g, hgd, hgexp, hgc⟩ := exists_log_on_ball hRpos hζd hζ0
  have hgre : ∀ z ∈ Metric.ball c R, (g z).re = Real.log ‖riemannZeta z‖ := by
    intro z hz
    rw [← hgexp z hz, Complex.norm_exp, Real.log_exp]
  have hcmem : c ∈ Metric.ball c R := Metric.mem_ball_self hRpos
  have hζc0 := hζ0 c hcmem
  have hζc_up : ‖riemannZeta c‖ ≤ C₁ := hζ₁ c (by rw [hcre]; norm_num)
  have hζc_lo : L ≤ ‖riemannZeta c‖ := by
    have h := hζi c (by rw [hcre]; norm_num)
    rw [norm_inv] at h
    rw [hL]
    exact inv_le_of_inv_le₀ (norm_pos_iff.mpr hζc0) h
  have hlogc_lo : Real.log L ≤ Real.log ‖riemannZeta c‖ := Real.log_le_log hLpos hζc_lo
  have hgc_le : ‖g c‖ ≤ Kc := by
    rw [hgc]
    refine (norm_log_le _).trans ?_
    have h2 : Real.log ‖riemannZeta c‖ ≤ Real.log C₁ :=
      Real.log_le_log (norm_pos_iff.mpr hζc0) hζc_up
    have habs : |Real.log ‖riemannZeta c‖| ≤ |Real.log L| + |Real.log C₁| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log L), abs_nonneg (Real.log C₁)]
      · linarith [le_abs_self (Real.log C₁), abs_nonneg (Real.log L)]
    rw [hKc]
    linarith
  -- 안쪽 원판: 반지름 `3/4` 위 보렐–카라테오도리
  have h34R : (3 / 4 : ℝ) < R := by rw [hR]; linarith
  have hsub34 : Metric.ball c (3 / 4) ⊆ Metric.ball c R := Metric.ball_subset_ball h34R.le
  have hinner : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 2 → ‖g z‖ ≤ K₁ := by
    intro z hz
    have hre : ∀ x ∈ Metric.ball c (3 / 4), (g x).re - (g c).re ≤ M₁ := by
      intro x hx
      have hxR := hsub34 hx
      rw [hgre x hxR, hgre c hcmem]
      have hx' : 1 + 1 / 4 ≤ x.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have := (re_le_re_add_norm x c).1
        rw [hcre] at this
        linarith
      have hup : Real.log ‖riemannZeta x‖ ≤ Real.log C₄ :=
        Real.log_le_log (norm_pos_iff.mpr (hζ0 x hxR)) (hζ₄ x hx')
      rw [hM₁]
      linarith [le_abs_self (Real.log C₄), neg_abs_le (Real.log L)]
    have h := norm_sub_le_of_re_sub_le hM₁pos (by norm_num) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
      (hgd.mono hsub34) hre hz
    have h' : 2 * M₁ * (1 / 2) / (3 / 4 - 1 / 2) = 4 * M₁ := by ring
    rw [h'] at h
    have htri := norm_add_le (g c) (g z - g c)
    rw [add_sub_cancel] at htri
    rw [hK₁]
    linarith
  -- 바깥 원판: 반지름 `R` 위 보렐–카라테오도리
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = 1 / 2 * Real.log |s.im| + B := ⟨_, rfl⟩
  have hMtpos : 0 < Mt := by rw [hMt]; positivity
  have hr₃R : r₃ < R := by rw [hr₃, hR]; linarith
  have hr₃pos : 0 < r₃ := by rw [hr₃]; linarith
  have houter : ∀ z : ℂ, ‖z - c‖ ≤ r₃ → ‖g z‖ ≤ Kc + 12 * Mt / δ := by
    intro z hz
    have hre : ∀ x ∈ Metric.ball c R, (g x).re - (g c).re ≤ Mt := by
      intro x hx
      rw [hgre x hx, hgre c hcmem]
      obtain ⟨hx1, hx2, hx3, -⟩ := hball x hx
      have hbound := hζA x (by linarith) (by linarith)
      have hpow : |x.im| ^ (1 / 2 : ℝ) ≤ (2 * |s.im|) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hx3 (by norm_num)
      have hpos2 : 0 < 2 * |s.im| := by linarith
      have hup : ‖riemannZeta x‖ ≤ A * (2 * |s.im|) ^ (1 / 2 : ℝ) :=
        hbound.trans (mul_le_mul_of_nonneg_left hpow hA.le)
      have hlog : Real.log ‖riemannZeta x‖ ≤
          Real.log A + 1 / 2 * (Real.log 2 + Real.log |s.im|) := by
        have h0 : 0 < ‖riemannZeta x‖ := norm_pos_iff.mpr (hζ0 x hx)
        calc Real.log ‖riemannZeta x‖ ≤ Real.log (A * (2 * |s.im|) ^ (1 / 2 : ℝ)) :=
              Real.log_le_log h0 hup
          _ = Real.log A + 1 / 2 * (Real.log 2 + Real.log |s.im|) := by
              rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hpos2 _).ne',
                Real.log_rpow hpos2, Real.log_mul two_ne_zero (by linarith)]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
        linarith
      have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [hMt, hB]
      linarith [le_abs_self (Real.log A), neg_abs_le (Real.log L)]
    have h := norm_sub_le_of_re_sub_le hMtpos hr₃pos.le hr₃R hgd hre hz
    have h' : 2 * Mt * r₃ / (R - r₃) ≤ 12 * Mt / δ := by
      have hRr : R - r₃ = δ / 4 := by rw [hR, hr₃]; ring
      rw [hRr, div_le_div_iff₀ (by positivity) hδ]
      have : r₃ ≤ 3 / 2 := by rw [hr₃]; linarith
      nlinarith [mul_nonneg (mul_nonneg hMtpos.le hδ.le) (by linarith : (0 : ℝ) ≤ 3 / 2 - r₃)]
    have htri := norm_add_le (g c) (g z - g c)
    rw [add_sub_cancel] at htri
    linarith
  -- 목표점
  have hsc : ‖s - c‖ = 2 - s.re := by
    have hsc' : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hc]
    rw [hsc', Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hsmem : s ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm, hsc, hR]
    linarith
  refine ⟨g s, hgexp s hsmem, ?_⟩
  rcases le_or_gt s.re (3 / 2) with hs32 | hs32
  · -- 세 원 정리
    have hlo : (1 / 2 : ℝ) ≤ ‖s - c‖ := by rw [hsc]; linarith
    have hhi : ‖s - c‖ ≤ r₃ := by rw [hsc, hr₃]; linarith
    have h3c := three_circles (g := g) (c := c) (r₁ := 1 / 2) (r₃ := r₃) (R := R)
      (a := K₁) (b := Kc + 12 * Mt / δ) (by norm_num) (by linarith) hr₃R hgd
      (fun z hz => hinner z hz.le) houter hlo hhi
    set θ : ℝ := (Real.log ‖s - c‖ - Real.log (1 / 2)) / (Real.log r₃ - Real.log (1 / 2))
      with hθ
    have hθ0 : 0 ≤ θ := by
      rw [hθ]
      apply div_nonneg _ (by linarith)
      linarith [Real.log_le_log (by norm_num) hlo]
    have hθθm : θ ≤ θm := by
      rw [hθ, hθm]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have : ‖s - c‖ ≤ 3 / 2 - δ := by rw [hsc]; linarith
      linarith [Real.log_le_log (by linarith) this]
    have hK₃1 : 1 ≤ Kc + 12 * Mt / δ := by
      have : 0 ≤ 12 * Mt / δ := by positivity
      linarith
    have hA1 : K₁ ^ (1 - θ) ≤ K₁ := by
      calc K₁ ^ (1 - θ) ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK₁1 (by linarith)
        _ = K₁ := Real.rpow_one K₁
    have hB1 : (Kc + 12 * Mt / δ) ^ θ ≤ μ * (Kc + 12 * Mt / δ) + Y :=
      (Real.rpow_le_rpow_of_exponent_le hK₃1 hθθm).trans (hY _ hK₃1)
    have hprod : ‖g s‖ ≤ K₁ * (μ * (Kc + 12 * Mt / δ) + Y) :=
      h3c.trans (mul_le_mul hA1 hB1 (by positivity) (by linarith))
    have hident : K₁ * (μ * (Kc + 12 * Mt / δ) + Y) =
        lam * Real.log |s.im| + μ * K₁ * (Kc + 12 * B / δ) + K₁ * Y := by
      rw [hμ, hMt]
      field_simp
      ring
    rw [hident] at hprod
    linarith
  · -- 안쪽 원판
    have h := hinner s (by rw [hsc]; linarith)
    have : 0 ≤ μ * K₁ * (Kc + 12 * B / δ) + K₁ * Y := by positivity
    have := mul_nonneg hlam.le hlogt
    linarith

/-- **리만 가설 아래 `ζ(s)⁻¹` 의 성장.** `1/2 + δ ≤ Re s ≤ 2`, `|Im s| ≥ 2` 에서
`‖ζ(s)⁻¹‖ ≤ C |Im s|^{ε}`. -/
theorem inv_zeta_growth_of_rh (hRH : RiemannHypothesis) (δ ε : ℝ) (hδ : 0 < δ)
    (hδ_half : δ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ ε := by
  obtain ⟨C, hC⟩ := exists_log_zeta_bound hRH δ ε hδ hδ_half hε
  obtain ⟨Ck, hCk⟩ := exists_bound_of_continuousAt_strip (f := fun z => (riemannZeta z)⁻¹)
    (a := 1 / 2 + δ) (b := 2) (T := 4) (fun z h1 _ h3 _ => by
      have hz1 : z ≠ 1 := fun h => by
        rw [h, Complex.one_im, abs_zero] at h3
        norm_num at h3
      exact (differentiableAt_riemannZeta hz1).continuousAt.inv₀
        (riemannZeta_ne_zero_of_rh hRH (by linarith) hz1))
  refine ⟨Real.exp C + |Ck| + 1, by positivity, fun s h1 h2 h3 => ?_⟩
  have hpow : 1 ≤ |s.im| ^ ε := Real.one_le_rpow (by linarith) hε.le
  rcases le_or_gt 4 |s.im| with h4 | h4
  · obtain ⟨w, hw, hwb⟩ := hC s h1 h2 h4
    have hb := (norm_le_of_exp_eq (by linarith) hw hwb).2
    calc ‖(riemannZeta s)⁻¹‖ ≤ Real.exp C * |s.im| ^ ε := hb
      _ ≤ (Real.exp C + |Ck| + 1) * |s.im| ^ ε := by
        gcongr
        linarith [abs_nonneg Ck]
  · have hb : ‖(riemannZeta s)⁻¹‖ ≤ Ck := hCk s h1 h2 h3 h4.le
    calc ‖(riemannZeta s)⁻¹‖ ≤ Ck := hb
      _ ≤ (Real.exp C + |Ck| + 1) * 1 := by linarith [le_abs_self Ck, Real.exp_pos C]
      _ ≤ (Real.exp C + |Ck| + 1) * |s.im| ^ ε := by gcongr

/-! ## 6. 리만 가설 아래 임계선까지의 성장 -/

/-- **리만 가설 아래 `ζ(s)` 의 성장.** `1/2 ≤ Re s ≤ 2`, `|Im s| ≥ 2` 에서
`‖ζ(s)‖ ≤ C |Im s|^{ε}`. `1/2 ≤ Re s < 1/2 + δ₁` 은 중심 `1 + i Im s` 의 세 원 정리로
`Re s ≥ 1/2 + δ₁` 의 상계와 `Re s ≥ 1/4` 의 상계를 잇는다. -/
theorem zeta_growth_of_rh (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ ε := by
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = min (1 / 4) (ε / 24) := ⟨_, rfl⟩
  have hδ₁pos : 0 < δ₁ := by rw [hδ₁]; exact lt_min (by norm_num) (by positivity)
  have hδ₁4 : δ₁ ≤ 1 / 4 := by rw [hδ₁]; exact min_le_left _ _
  have hδ₁ε : δ₁ ≤ ε / 24 := by rw [hδ₁]; exact min_le_right _ _
  obtain ⟨C, hC⟩ := exists_log_zeta_bound hRH δ₁ (ε / 2) hδ₁pos (by linarith) (by positivity)
  obtain ⟨A, hA, hζA⟩ := zeta_sqrt_bound
  obtain ⟨Ck, hCk⟩ := exists_bound_of_continuousAt_strip (f := riemannZeta)
    (a := 1 / 2) (b := 2) (T := 5) (fun z _ _ h3 _ => by
      have hz1 : z ≠ 1 := fun h => by
        rw [h, Complex.one_im, abs_zero] at h3
        norm_num at h3
      exact (differentiableAt_riemannZeta hz1).continuousAt)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.exp C * 2 ^ (ε / 2) + 2 * A + 12 := ⟨_, rfl⟩
  have hDA : 2 * A + 12 ≤ D := by
    rw [hD]
    have := mul_pos (Real.exp_pos C) (Real.rpow_pos_of_pos two_pos (ε / 2))
    linarith
  have hDpos : 0 < D := by linarith
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 / 2 - δ₁ := ⟨_, rfl⟩
  have hr₁pos : 0 < r₁ := by rw [hr₁]; linarith
  have hr₁34 : r₁ < 3 / 4 := by rw [hr₁]; linarith
  have hlogr₁ : Real.log r₁ < Real.log (3 / 4) := Real.log_lt_log hr₁pos hr₁34
  have hθmax : (Real.log (1 / 2) - Real.log r₁) / (Real.log (3 / 4) - Real.log r₁) ≤ ε / 2 := by
    have hden : 1 / 3 ≤ Real.log (3 / 4) - Real.log r₁ := by
      have h1 : Real.log r₁ ≤ Real.log (1 / 2) :=
        Real.log_le_log hr₁pos (by rw [hr₁]; linarith)
      have h2 : Real.log (3 / 4) - Real.log (1 / 2) = Real.log (3 / 2) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      norm_num at h3
      linarith
    have hnum : Real.log (1 / 2) - Real.log r₁ ≤ 4 * δ₁ := by
      rw [← Real.log_div (by norm_num) hr₁pos.ne']
      have h := Real.log_le_sub_one_of_pos (show 0 < (1 / 2) / r₁ by positivity)
      have h' : (1 / 2) / r₁ - 1 ≤ 4 * δ₁ := by
        rw [div_sub_one hr₁pos.ne', div_le_iff₀ hr₁pos, hr₁]
        nlinarith [mul_nonneg hδ₁pos.le (by linarith : (0 : ℝ) ≤ 1 / 4 - δ₁)]
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ ε / 2)]
  refine ⟨D + Real.exp C + |Ck| + 1, by positivity, fun s h1 h2 h3 => ?_⟩
  have hpow1 : 1 ≤ |s.im| ^ ε := Real.one_le_rpow (by linarith) hε.le
  rcases le_or_gt 5 |s.im| with h5 | h5
  · have hX : 0 < |s.im| := by linarith
    rcases le_or_gt (1 / 2 + δ₁) s.re with hσ | hσ
    · obtain ⟨w, hw, hwb⟩ := hC s hσ h2 (by linarith)
      have hb := (norm_le_of_exp_eq hX hw hwb).1
      have hpow : |s.im| ^ (ε / 2) ≤ |s.im| ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc ‖riemannZeta s‖ ≤ Real.exp C * |s.im| ^ (ε / 2) := hb
        _ ≤ Real.exp C * |s.im| ^ ε := by gcongr
        _ ≤ (D + Real.exp C + |Ck| + 1) * |s.im| ^ ε := by
          gcongr
          linarith [abs_nonneg Ck]
    · obtain ⟨E, hE⟩ : ∃ E : ℝ, E = D * |s.im| ^ (ε / 2) := ⟨_, rfl⟩
      have hXε : 1 ≤ |s.im| ^ (ε / 2) := Real.one_le_rpow (by linarith) (by positivity)
      have hEpos : 0 < E := by rw [hE]; positivity
      set c : ℂ := ⟨1, s.im⟩ with hc
      have hcre : c.re = 1 := rfl
      have hcim : c.im = s.im := rfl
      have hne1 : ∀ z : ℂ, ‖z - c‖ < 1 → z ≠ 1 := by
        intro z hz h
        have him := (abs_im_le_abs_im_add_norm z c).1
        have hz0 : z.im = 0 := by rw [h, Complex.one_im]
        rw [hcim, hz0, abs_zero] at him
        linarith
      have hd : DifferentiableOn ℂ (fun z => riemannZeta z / E) (Metric.ball c 1) := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        exact ((differentiableAt_riemannZeta (hne1 z hz)).div_const _).differentiableWithinAt
      have hnormE : ∀ z : ℂ, ‖riemannZeta z / E‖ = ‖riemannZeta z‖ / E := fun z => by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hEpos.le]
      have ha : ∀ z : ℂ, ‖z - c‖ = r₁ → ‖riemannZeta z / E‖ ≤ 1 := by
        intro z hz
        obtain ⟨hre1, hre2⟩ := re_le_re_add_norm z c
        obtain ⟨him1, him2⟩ := abs_im_le_abs_im_add_norm z c
        rw [hcre, hz] at hre1 hre2
        rw [hcim, hz] at him1 him2
        obtain ⟨w, hw, hwb⟩ := hC z (by linarith) (by linarith) (by linarith)
        have hb := (norm_le_of_exp_eq (by linarith) hw hwb).1
        have hz2 : |z.im| ≤ 2 * |s.im| := by linarith
        have hpow : |z.im| ^ (ε / 2) ≤ (2 * |s.im|) ^ (ε / 2) :=
          Real.rpow_le_rpow (abs_nonneg _) hz2 (by positivity)
        have hmul : (2 * |s.im|) ^ (ε / 2) = 2 ^ (ε / 2) * |s.im| ^ (ε / 2) :=
          Real.mul_rpow (by norm_num) hX.le
        have hζz : ‖riemannZeta z‖ ≤ E := by
          calc ‖riemannZeta z‖ ≤ Real.exp C * |z.im| ^ (ε / 2) := hb
            _ ≤ Real.exp C * (2 * |s.im|) ^ (ε / 2) := by gcongr
            _ = (Real.exp C * 2 ^ (ε / 2)) * |s.im| ^ (ε / 2) := by rw [hmul]; ring
            _ ≤ D * |s.im| ^ (ε / 2) := by
              gcongr
              rw [hD]
              linarith
            _ = E := hE.symm
        rw [hnormE, div_le_one hEpos]
        exact hζz
      have hbo : ∀ z : ℂ, ‖z - c‖ ≤ 3 / 4 → ‖riemannZeta z / E‖ ≤ |s.im| := by
        intro z hz
        obtain ⟨hre1, hre2⟩ := re_le_re_add_norm z c
        obtain ⟨him1, him2⟩ := abs_im_le_abs_im_add_norm z c
        rw [hcre] at hre1 hre2
        rw [hcim] at him1 him2
        have hz2 : 2 ≤ |z.im| := by linarith
        have hz2' : |z.im| ≤ 2 * |s.im| := by linarith
        have hζz : ‖riemannZeta z‖ ≤ D * |s.im| := by
          rcases le_or_gt (1 / 2) z.re with hzr | hzr
          · have hsq : |z.im| ^ (1 / 2 : ℝ) ≤ |z.im| := by
              calc |z.im| ^ (1 / 2 : ℝ) ≤ |z.im| ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                _ = |z.im| := Real.rpow_one _
            calc ‖riemannZeta z‖ ≤ A * |z.im| ^ (1 / 2 : ℝ) := hζA z hzr hz2
              _ ≤ A * (2 * |s.im|) := by gcongr; linarith
              _ = (2 * A) * |s.im| := by ring
              _ ≤ D * |s.im| := mul_le_mul_of_nonneg_right (by linarith) hX.le
          · calc ‖riemannZeta z‖ ≤ 6 * |z.im| :=
                  norm_riemannZeta_le_left (by linarith) hzr.le hz2
              _ ≤ 12 * |s.im| := by linarith
              _ ≤ D * |s.im| := mul_le_mul_of_nonneg_right (by linarith) hX.le
        rw [hnormE, div_le_iff₀ hEpos, hE]
        calc ‖riemannZeta z‖ ≤ D * |s.im| := hζz
          _ = D * |s.im| * 1 := by ring
          _ ≤ D * |s.im| * |s.im| ^ (ε / 2) :=
              mul_le_mul_of_nonneg_left hXε (by positivity)
          _ = |s.im| * (D * |s.im| ^ (ε / 2)) := by ring
      have hsc : ‖s - c‖ = 1 - s.re := by
        have hsc' : s - c = ((s.re - 1 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hc]
        rw [hsc', Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      have hlo : r₁ ≤ ‖s - c‖ := by rw [hsc, hr₁]; linarith
      have hhi : ‖s - c‖ ≤ 3 / 4 := by rw [hsc]; linarith
      have h3c := three_circles (g := fun z => riemannZeta z / E) (c := c) (r₁ := r₁)
        (r₃ := 3 / 4) (R := 1) (a := 1) (b := |s.im|) hr₁pos hr₁34 (by norm_num) hd ha hbo
        hlo hhi
      rw [Real.one_rpow, one_mul] at h3c
      have hθle : (Real.log ‖s - c‖ - Real.log r₁) / (Real.log (3 / 4) - Real.log r₁)
          ≤ ε / 2 := by
        refine le_trans ?_ hθmax
        apply div_le_div_of_nonneg_right _ (by linarith)
        have : ‖s - c‖ ≤ 1 / 2 := by rw [hsc]; linarith
        linarith [Real.log_le_log (by linarith) this]
      have hhs : ‖riemannZeta s / E‖ ≤ |s.im| ^ (ε / 2) :=
        h3c.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hθle)
      rw [hnormE, div_le_iff₀ hEpos] at hhs
      have hsplit : |s.im| ^ ε = |s.im| ^ (ε / 2) * |s.im| ^ (ε / 2) := by
        rw [← Real.rpow_add hX, add_halves]
      calc ‖riemannZeta s‖ ≤ |s.im| ^ (ε / 2) * E := hhs
        _ = D * |s.im| ^ ε := by rw [hE, hsplit]; ring
        _ ≤ (D + Real.exp C + |Ck| + 1) * |s.im| ^ ε := by
          gcongr
          linarith [Real.exp_pos C, abs_nonneg Ck]
  · have hb : ‖riemannZeta s‖ ≤ Ck := hCk s h1 h2 h3 h5.le
    calc ‖riemannZeta s‖ ≤ Ck := hb
      _ ≤ (D + Real.exp C + |Ck| + 1) * 1 := by linarith [le_abs_self Ck, Real.exp_pos C]
      _ ≤ (D + Real.exp C + |Ck| + 1) * |s.im| ^ ε := by gcongr

end Gear.PD.Ch2.RH.ZetaGrowth

/-! ## 쓰인 공리 -/

