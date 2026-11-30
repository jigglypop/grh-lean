-- HARNESS_TYPE: TYPE_2

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Gear.PD.Ch2_RH_Space

/-!
# 임계띠의 분수부 적분 공식

제4편 제1장 0.1 절 도구 5 의 「표준 분수부 적분 공식」

`ζ(s) = -s ∫_0^∞ τ̄(r) r^{-s-1} dr`  (`0 < Re s < 1`)

을 Mathlib 의 `riemannZeta` 에 대해 증명한다. Mathlib 에는 이 꼴이 없으므로 다음 순서로 유도한다.

1. `Re s > 1` 에서 아벨 합 공식 (`LSeries_eq_mul_integral'`) 으로
   `ζ(s) = s / (s - 1) - s ∫_1^∞ {t} t^{-s-1} dt`.
2. 오른쪽 적분은 `Re s > 0` 에서 `s` 에 대해 미분가능하다 (`mellin_differentiableAt_of_isBigO_rpow`).
3. 항등 정리 (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) 로 `1` 을 피하는
   연결 열린집합 `stripDomain` 까지 1 의 등식을 옮긴다.
4. 임계띠에서 `∫_0^1 t · t^{-s-1} dt = 1 / (1 - s)` 를 더한다.
-/

section

namespace Gear.PD.Ch2.RH

open MeasureTheory Set Filter Topology Complex Asymptotics

/-- `(1, ∞)` 위의 분수부 `{t}`. -/
noncomputable def fracTail : ℝ → ℂ := indicator (Ioi (1 : ℝ)) fun t => ((Int.fract t : ℝ) : ℂ)

theorem norm_fracTail_le (t : ℝ) : ‖fracTail t‖ ≤ 1 := by
  unfold fracTail
  by_cases h : t ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [indicator_of_notMem h, norm_zero]
    exact zero_le_one

theorem measurable_fracTail : Measurable fracTail :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi

theorem locallyIntegrableOn_fracTail : LocallyIntegrableOn fracTail (Ioi 0) := by
  have h : LocallyIntegrable fracTail :=
    (locallyIntegrable_const (1 : ℝ)).mono measurable_fracTail.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa using norm_fracTail_le t)
  exact h.locallyIntegrableOn _

theorem fracTail_isBigO_top : fracTail =O[atTop] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  simpa using norm_fracTail_le t

theorem fracTail_isBigO_bot (b : ℝ) : fracTail =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-b) := by
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℂ) = fracTail t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with t ht
    have hnot : t ∉ Ioi (1 : ℝ) := fun h => lt_asymm (mem_Ioi.mp h) ht
    exact (indicator_of_notMem hnot _).symm
  exact (isBigO_zero _ _).congr' h0 EventuallyEq.rfl

theorem mellinConvergent_fracTail {s : ℂ} (hs : 0 < s.re) : MellinConvergent fracTail (-s) :=
  mellinConvergent_of_isBigO_rpow (a := 0) (b := (-s).re - 1) locallyIntegrableOn_fracTail
    fracTail_isBigO_top (by simpa using hs) (fracTail_isBigO_bot _) (by linarith)

theorem differentiableAt_mellin_fracTail {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin fracTail (-z)) s := by
  have h : DifferentiableAt ℂ (mellin fracTail) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re - 1)
      locallyIntegrableOn_fracTail fracTail_isBigO_top (by simpa using hs)
      (fracTail_isBigO_bot _) (by linarith)
  exact h.comp s differentiableAt_id.neg

theorem Ioi_zero_inter_Ioi_one : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := by
  ext x
  simp only [mem_inter_iff, mem_Ioi]
  exact ⟨fun h => h.2, fun h => ⟨lt_trans zero_lt_one h, h⟩⟩

/-- `fracTail` 의 멜린 변환은 `(1, ∞)` 위의 적분이다. -/
theorem mellin_fracTail (s' : ℂ) :
    mellin fracTail s' = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s' - 1) * ((Int.fract t : ℝ) : ℂ) := by
  have h : ∀ t : ℝ, (t : ℂ) ^ (s' - 1) • fracTail t
      = indicator (Ioi (1 : ℝ)) (fun t : ℝ => (t : ℂ) ^ (s' - 1) * ((Int.fract t : ℝ) : ℂ)) t := by
    intro t
    unfold fracTail
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  rw [mellin]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_zero_inter_Ioi_one]

/-- `Re s > 1` 에서 `ζ(s) = s / (s - 1) - s ∫_1^∞ {t} t^{-s-1} dt`. -/
theorem riemannZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * mellin fracTail (-s) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h' : s = 1 := sub_eq_zero.mp h
    rw [h', Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hL : LSeries (fun _ => (1 : ℂ)) s = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs, LSeries]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, zero_cpow hs0]
    · simp [LSeries.term, hn]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    simp only [norm_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      mul_one, Real.rpow_one]
    exact isBigO_refl _ _
  have h1 := LSeries_eq_mul_integral' (fun _ => (1 : ℂ)) zero_le_one hs hO
  rw [hL] at h1
  have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one
  have hint2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)) (Ioi 1) := by
    have hconv := mellinConvergent_fracTail (lt_trans zero_lt_one hs)
    refine (hconv.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    simp only [fracTail, indicator_of_mem ht, smul_eq_mul]
  have hcongr : ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1))
      = ∫ t in Ioi (1 : ℝ), ((t : ℂ) ^ (-s) - (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hflR : ((⌊t⌋₊ : ℕ) : ℝ) = t - Int.fract t := by
      rw [natCast_floor_eq_intCast_floor ht0.le, Int.fract]
      ring
    have hfl : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [← ofReal_sub, ← hflR, ofReal_natCast]
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      have h := Complex.cpow_add (1 : ℂ) (-s - 1) htne
      rw [Complex.cpow_one] at h
      rw [← h]
      congr 1
      ring
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    rw [hfl, neg_add', hpow]
    ring
  rw [h1, mellin_fracTail, hcongr, integral_sub hint1 hint2,
    integral_Ioi_cpow_of_lt (a := -s) (by simpa using hs) zero_lt_one]
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  simp only [ofReal_one, one_cpow]
  field_simp
  ring

/-- `1` 을 피하고 임계띠와 `Re s > 1` 을 잇는 연결 열린집합. -/
def stripDomain : Set ℂ :=
  ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) ∪
    {s : ℂ | 1 < s.re}

theorem isOpen_stripDomain : IsOpen stripDomain := by
  have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {s : ℂ | s.re < 1} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const continuous_im
  have h4 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  exact ((h1.inter h2).union (h1.inter h3)).union h4

theorem isPreconnected_stripDomain : IsPreconnected stripDomain := by
  have c1 : Convex ℝ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  have c2 : Convex ℝ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have c3 : Convex ℝ {s : ℂ | 1 < s.re} := convex_halfSpace_re_gt 1
  have m1 : ((1 / 2 : ℂ) + I) ∈ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) := by
    constructor <;> simp
    norm_num
  have m2 : ((1 / 2 : ℂ) + I) ∈ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) := by
    constructor <;> simp
  have m3 : ((2 : ℂ) + I) ∈ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) := by
    constructor <;> simp
  have m4 : ((2 : ℂ) + I) ∈ {s : ℂ | 1 < s.re} := by
    simp
  have h12 : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) ∪
      ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im})) :=
    IsPreconnected.union' ⟨_, m1, m2⟩ c1.isPreconnected c2.isPreconnected
  exact IsPreconnected.union' ⟨_, Or.inr m3, m4⟩ h12 c3.isPreconnected

theorem ne_one_of_mem_stripDomain {z : ℂ} (hz : z ∈ stripDomain) : z ≠ 1 := by
  rintro rfl
  rcases hz with (⟨_, h⟩ | ⟨_, h⟩) | h
  · simp at h
  · simp at h
  · simp at h

theorem re_pos_of_mem_stripDomain {z : ℂ} (hz : z ∈ stripDomain) : 0 < z.re := by
  rcases hz with (⟨h, _⟩ | ⟨h, _⟩) | h
  · exact h
  · exact h
  · exact lt_trans zero_lt_one h

/-- `stripDomain` 전체에서 `ζ(s) = s / (s - 1) - s ∫_1^∞ {t} t^{-s-1} dt`. -/
theorem riemannZeta_eq_on_stripDomain {s : ℂ} (hs : s ∈ stripDomain) :
    riemannZeta s = s / (s - 1) - s * mellin fracTail (-s) := by
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ => riemannZeta z - (z / (z - 1) - z * mellin fracTail (-z))) stripDomain := by
    intro z hz
    have h1 : z ≠ 1 := ne_one_of_mem_stripDomain hz
    have h1' : z - 1 ≠ 0 := sub_ne_zero.mpr h1
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_riemannZeta h1).sub ?_
    have hq : DifferentiableAt ℂ (fun w : ℂ => w / (w - 1)) z :=
      (differentiableAt_id (x := z)).div ((differentiableAt_id (x := z)).sub_const (1 : ℂ)) h1'
    refine hq.sub ?_
    exact differentiableAt_id.mul (differentiableAt_mellin_fracTail (re_pos_of_mem_stripDomain hz))
  have han := hdiff.analyticOnNhd isOpen_stripDomain
  have h2mem : (2 : ℂ) ∈ stripDomain := Or.inr (by simp)
  have hev : (fun z : ℂ => riemannZeta z - (z / (z - 1) - z * mellin fracTail (-z)))
      =ᶠ[𝓝 (2 : ℂ)] 0 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
    show riemannZeta z - (z / (z - 1) - z * mellin fracTail (-z)) = 0
    rw [riemannZeta_eq_of_one_lt_re hz, sub_self]
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_stripDomain h2mem hev hs
  exact sub_eq_zero.mp h

/-! ## 임계띠의 공식 -/

/-- 중점 톱니의 복소값 `τ̄`. -/
noncomputable def tauC : ℝ → ℂ := fun t => (tauBar t : ℂ)

/-- `(0, ∞)` 의 거의 모든 점에서 `τ̄ = t · 𝟙_{(0,1]} + {t} · 𝟙_{(1,∞)}`. -/
theorem tauC_ae_eq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    tauC t = indicator (Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t + fracTail t := by
  have hcount : (range ((↑) : ℤ → ℝ)).Countable := countable_range _
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range ((↑) : ℤ → ℝ) := hcount.ae_notMem _
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with t htZ ht0
  have ht0' : (0 : ℝ) < t := ht0
  have hfr : Int.fract t ≠ 0 := by
    intro h
    exact htZ ⟨⌊t⌋, (sub_eq_zero.mp h).symm⟩
  have htau : tauBar t = Int.fract t := by
    unfold tauBar
    rw [ite_eq_right hfr]
  have ht1 : t ≠ 1 := fun h => htZ ⟨1, by simp [h]⟩
  unfold tauC fracTail
  rcases lt_or_gt_of_ne ht1 with h | h
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0', h.le⟩
    have hnot : t ∉ Ioi (1 : ℝ) := not_lt.mpr h.le
    rw [indicator_of_mem hmem, indicator_of_notMem hnot, add_zero, cpow_one, htau,
      Int.fract_eq_self.mpr ⟨ht0'.le, h⟩]
  · have hnot : t ∉ Ioc (0 : ℝ) 1 := fun hh => absurd hh.2 (not_le.mpr h)
    have hmem : t ∈ Ioi (1 : ℝ) := h
    rw [indicator_of_notMem hnot, indicator_of_mem hmem, zero_add, htau]

/-- 임계띠에서 `τ̄` 의 멜린 적분은 적분가능하고 값은 `1 / (1 - s) + ∫_1^∞ {t} t^{-s-1} dt` 이다. -/
theorem hasMellin_tauC {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasMellin tauC (-s) (1 / (-s + 1) + mellin fracTail (-s)) := by
  have hA : HasMellin (indicator (Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ))) (-s)
      (1 / (-s + 1)) :=
    hasMellin_cpow_Ioc 1 (by rw [Complex.neg_re, Complex.one_re]; linarith)
  have hB : MellinConvergent fracTail (-s) := mellinConvergent_fracTail h0
  have hsum := hasMellin_add hA.1 hB
  rw [hA.2] at hsum
  have hEq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • tauC t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ => (t : ℂ) ^ (-s - 1) •
        (indicator (Ioc (0 : ℝ) 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t + fracTail t) := by
    filter_upwards [tauC_ae_eq] with t ht
    rw [ht]
  refine ⟨?_, ?_⟩
  · exact hsum.1.congr hEq.symm
  · have h2 := hsum.2
    rw [mellin] at h2 ⊢
    rw [integral_congr_ae hEq]
    exact h2

/-- **임계띠의 분수부 적분 공식.** `0 < Re s < 1` 에서 `ζ(s) = -s ∫_0^∞ τ̄(r) r^{-s-1} dr`. -/
theorem riemannZeta_eq_neg_mul_mellin_tauC {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = -s * mellin tauC (-s) := by
  have hmem : s ∈ stripDomain := Or.inl (Or.inl ⟨h0, h1⟩)
  rw [riemannZeta_eq_on_stripDomain hmem, (hasMellin_tauC h0 h1).2]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h' : s = 1 := sub_eq_zero.mp h
    rw [h', Complex.one_re] at h1
    exact lt_irrefl _ h1
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  field_simp
  ring

end Gear.PD.Ch2.RH

/-! ## 쓰인 공리 -/

