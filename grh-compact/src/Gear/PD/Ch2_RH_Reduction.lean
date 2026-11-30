-- HARNESS_TYPE: TYPE_2

import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Gear.PD.Ch2_RH_Space

/-!
# 제4편 제1장 정리 7(f): 제곱인수 없는 `D_a τ̄` 의 폐포와 `𝒲_K` 의 폐포

제곱인수가 없는 `a` 들의 유한합 `∑_a c_a D_a τ̄` 로 `h` 를 근사하면 `κ = ∑_a c_a / a` 를 빼서 `∑_a c_a γ_a` 로 바꿀
수 있고, 제곱인수가 없는 `a` 는 충분히 큰 `K` 에서 `M_K` 를 나눈다. 결과는 동치

`h ∈ closure (span {D_a τ̄ : a 제곱인수 없음}) ↔ h ∈ closure (⋃_{K ≥ 1} 𝒲_K)`

이다 (`mem_closure_squarefree_iff`).

증명의 열쇠는 연속 선형 사상 `T F = F - ⟪e, F⟫ τ̄`, `e(r) = r 𝟙(0 < r < 1)` 이다:
`⟪e, D_a τ̄⟫ = 1 / a`, `⟪e, h⟫ = 0` 이므로 `T (D_a τ̄) = γ_a`, `T h = h` 이다. 원고의 `κ_j` 가 `⟪e, G_j⟫` 이다.
-/

section

namespace Gear.PD.Ch2.RH

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ComplexConjugate

/-! ## 프라이모리얼과 제곱인수 없는 수 -/

theorem squarefree_primorialFirst (K : ℕ) : Squarefree (primorialFirst K) := by
  induction K with
  | zero => simp [primorialFirst]
  | succ K ih =>
    unfold primorialFirst at ih ⊢
    rw [Finset.prod_range_succ]
    refine (Nat.squarefree_mul ?_).mpr ⟨ih, Irreducible.squarefree (Nat.prime_nth_prime K)⟩
    refine Nat.Coprime.prod_left fun i hi => ?_
    refine (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime K)).mpr ?_
    exact fun h =>
      (Finset.mem_range.mp hi).ne (Nat.nth_injective Nat.infinite_setOfPred_prime h)

/-- 제곱인수가 없는 `a` 는 `M_{a+1}` 을 나눈다. -/
theorem dvd_primorialFirst_of_squarefree {a : ℕ} (ha : Squarefree a) :
    a ∣ primorialFirst (a + 1) := by
  have h1 : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree ha
  have h2 : primorialFirst (a + 1)
      = ∏ p ∈ (Finset.range (a + 1)).image (Nat.nth Nat.Prime), p := by
    unfold primorialFirst
    rw [Finset.prod_image fun x _ y _ h => Nat.nth_injective Nat.infinite_setOfPred_prime h]
  have hsub : a.primeFactors ⊆ (Finset.range (a + 1)).image (Nat.nth Nat.Prime) := by
    intro p hp
    obtain ⟨hpp, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr ?_, Nat.nth_count hpp⟩
    exact lt_of_le_of_lt (Nat.count_le (p := Nat.Prime)) (Nat.lt_succ_of_le hle)
  have h3 := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
  rw [h1, ← h2] at h3
  exact h3

/-! ## `D_a τ̄ ∈ H_*` -/

/-- 유계이고 첫 칸에서 `C r` 로 눌리는 가측 함수는 `H_*` 에 속한다. -/
theorem memLp_of_bounded_of_linear {f : ℝ → ℂ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ r, ‖f r‖ ≤ C) (h0 : ∀ r, 0 < r → r < 1 → ‖f r‖ ≤ C * r) : MemLp f 2 muStar := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hA : MemLp ((Ici (1 : ℝ)).indicator f) 2 muStar :=
    (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).mpr
      (MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC))
  have hB : MemLp ((Iio (1 : ℝ)).indicator f) 2 muStar := by
    rw [memLp_two_iff_integrable_sq_norm (hf.indicator measurableSet_Iio).aestronglyMeasurable,
      muStar, integrable_withDensity_iff_integrable_smul measurable_dens]
    have hfin : (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) 1) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (Measure.restrict_apply_le _ _)
    have hg : Integrable ((Ioo (0 : ℝ) 1).indicator fun _ : ℝ => C ^ 2)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (integrableOn_const hfin).integrable_indicator measurableSet_Ioo
    refine hg.mono' ?_ ?_
    · exact (measurable_dens.smul
        ((hf.indicator measurableSet_Iio).norm.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : (0 : ℝ) < r := hr
      by_cases h1 : r < 1
      · have hmem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, h1⟩
        have hmem' : r ∈ Iio (1 : ℝ) := h1
        have hb := h0 r hr0 h1
        have hn := norm_nonneg (f r)
        have hsq : ‖f r‖ ^ 2 ≤ (C * r) ^ 2 := pow_le_pow_left₀ hn hb 2
        have hval : dens r • ‖(Iio (1 : ℝ)).indicator f r‖ ^ 2 = (r ^ 2)⁻¹ * ‖f r‖ ^ 2 := by
          rw [indicator_of_mem hmem', NNReal.smul_def, smul_eq_mul, dens_coe_real]
        rw [hval, indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          inv_mul_le_iff₀ (by positivity)]
        nlinarith [hsq]
      · have hnot : r ∉ Iio (1 : ℝ) := h1
        have hnot' : r ∉ Ioo (0 : ℝ) 1 := fun h => h1 h.2
        rw [indicator_of_notMem hnot, indicator_of_notMem hnot', norm_zero]
        simp
  have hsum : (Ici (1 : ℝ)).indicator f + (Iio (1 : ℝ)).indicator f = f := by
    ext r
    by_cases h : r ∈ Ici (1 : ℝ)
    · have h' : r ∉ Iio (1 : ℝ) := fun hh => absurd (mem_Ici.mp h) (not_le.mpr (mem_Iio.mp hh))
      simp [indicator_of_mem h, indicator_of_notMem h']
    · have h' : r ∈ Iio (1 : ℝ) := mem_Iio.mpr (not_le.mp (fun hh => h (mem_Ici.mpr hh)))
      simp [indicator_of_notMem h, indicator_of_mem h']
  rw [← hsum]
  exact hA.add hB

/-- `D_a τ̄` 의 복소값: `r ↦ τ̄(r / a)`. -/
noncomputable def dilTauC (a : ℕ) : ℝ → ℂ := fun r => (tauBar (r / a) : ℂ)

theorem measurable_dilTauC (a : ℕ) : Measurable (dilTauC a) :=
  Complex.continuous_ofReal.measurable.comp (measurable_tauBar.comp (measurable_id.div_const _))

theorem dilTauC_of_mem_Ioo {a : ℕ} (ha : 0 < a) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    dilTauC a r = ((r / a : ℝ) : ℂ) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hapos : (0 : ℝ) < a := by linarith
  have h2 : 0 < r / a := div_pos h0 hapos
  have h3 : r / a < 1 := by
    rw [div_lt_one hapos]
    linarith
  change ((tauBar (r / a) : ℝ) : ℂ) = _
  rw [tauBar_of_mem_Ioo h2 h3]

theorem memLp_dilTau {a : ℕ} (ha : 0 < a) : MemLp (dilTauC a) 2 muStar := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine memLp_of_bounded_of_linear (measurable_dilTauC a) 1 ?_ ?_
  · intro r
    change ‖((tauBar (r / a) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tauBar_nonneg _)]
    exact tauBar_le_one _
  · intro r h0 h1
    rw [dilTauC_of_mem_Ioo ha h0 h1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg h0.le (by linarith)), one_mul]
    exact div_le_self h0.le ha'

/-- `D_a τ̄ ∈ H_*` (`a = 0` 에서는 `0` 으로 둔다). `dilLp 1 = τ̄`. -/
noncomputable def dilLp (a : ℕ) : Hstar :=
  if ha : 0 < a then (memLp_dilTau ha).toLp _ else 0

/-- `γ_a = D_a τ̄ - τ̄ / a` 를 `H_*` 의 원소로 적은 것. -/
theorem gammaLp_eq {a : ℕ} (ha : 0 < a) : gammaLp a = dilLp a - (a : ℂ)⁻¹ • dilLp 1 := by
  have h1 : gammaLp a = (memLp_gamma ha).toLp _ := dite_eq_left ha
  have h2 : dilLp a = (memLp_dilTau ha).toLp _ := dite_eq_left ha
  have h3 : dilLp 1 = (memLp_dilTau one_pos).toLp _ := dite_eq_left one_pos
  rw [h1, h2, h3, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
  refine Eventually.of_forall fun r => ?_
  simp only [dilTauC, gammaFn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one, div_one]
  push_cast
  ring

/-! ## 첫 칸의 기울기를 읽는 범함수 -/

/-- `e(r) = r 𝟙(0 < r < 1)`. -/
noncomputable def slopeFn : ℝ → ℂ := indicator (Ioo (0 : ℝ) 1) fun r => (r : ℂ)

theorem memLp_slope : MemLp slopeFn 2 muStar := by
  refine memLp_of_bounded_of_linear
    ((Complex.continuous_ofReal.measurable).indicator measurableSet_Ioo) 1 ?_ ?_
  · intro r
    unfold slopeFn
    by_cases h : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1]
      exact h.2.le
    · rw [indicator_of_notMem h, norm_zero]
      exact zero_le_one
  · intro r h0 h1
    have h : r ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
    unfold slopeFn
    rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, one_mul]

/-- `e ∈ H_*`. -/
noncomputable def slopeLp : Hstar := memLp_slope.toLp _

theorem Ioi_zero_inter_Ioo : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := by
  ext x
  simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- `⟪e, f⟫ = ∫_0^1 f(r) dr / r`. -/
theorem inner_slopeLp_toLp {f : ℝ → ℂ} (hf : MemLp f 2 muStar) :
    inner ℂ slopeLp (hf.toLp f) = ∫ r in Ioo (0 : ℝ) 1, ((r : ℂ))⁻¹ * f r := by
  unfold slopeLp
  rw [inner_toLp_toLp memLp_slope hf]
  have hpt : ∀ r : ℝ, (((r ^ 2)⁻¹ : ℝ) : ℂ) * (conj (slopeFn r) * f r)
      = indicator (Ioo (0 : ℝ) 1) (fun r : ℝ => ((r : ℂ))⁻¹ * f r) r := by
    intro r
    unfold slopeFn
    by_cases h : r ∈ Ioo (0 : ℝ) 1
    · have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.1.ne'
      rw [indicator_of_mem h, indicator_of_mem h, conj_ofReal]
      push_cast
      field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero, zero_mul, mul_zero]
  simp_rw [hpt]
  rw [setIntegral_indicator measurableSet_Ioo, Ioi_zero_inter_Ioo]

/-- `⟪e, D_a τ̄⟫ = 1 / a`. -/
theorem inner_slopeLp_dilLp {a : ℕ} (ha : 0 < a) : inner ℂ slopeLp (dilLp a) = (a : ℂ)⁻¹ := by
  have h2 : dilLp a = (memLp_dilTau ha).toLp _ := dite_eq_left ha
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [h2, inner_slopeLp_toLp]
  have hcongr : ∫ r in Ioo (0 : ℝ) 1, ((r : ℂ))⁻¹ * dilTauC a r
      = ∫ _r in Ioo (0 : ℝ) 1, (a : ℂ)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    simp only [dilTauC_of_mem_Ioo ha hr.1 hr.2]
    push_cast
    field_simp
  rw [hcongr, setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
  simp

/-- `⟪e, h⟫ = 0`. -/
theorem inner_slopeLp_hLp : inner ℂ slopeLp hLp = 0 := by
  unfold hLp
  rw [inner_slopeLp_toLp]
  have hcongr : ∫ r in Ioo (0 : ℝ) 1, ((r : ℂ))⁻¹ * (hFn r : ℂ)
      = ∫ _r in Ioo (0 : ℝ) 1, (0 : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h1 : hFn r = 0 := by
      unfold hFn
      rw [ite_eq_right (not_lt.mpr hr.2.le)]
    simp only [h1, ofReal_zero, mul_zero]
  rw [hcongr, integral_zero]

/-! ## 환원 사상 `T F = F - ⟪e, F⟫ τ̄` -/

/-- `T F = F - ⟪e, F⟫ τ̄`. -/
noncomputable def reduceMap : Hstar →L[ℂ] Hstar :=
  ContinuousLinearMap.id ℂ Hstar - (innerSL ℂ slopeLp).smulRight (dilLp 1)

theorem reduceMap_apply (x : Hstar) :
    reduceMap x = x - inner ℂ slopeLp x • dilLp 1 := by
  simp [reduceMap, innerSL_apply_apply]

/-- `T (D_a τ̄) = γ_a`. -/
theorem reduceMap_dilLp {a : ℕ} (ha : 0 < a) : reduceMap (dilLp a) = gammaLp a := by
  rw [reduceMap_apply, inner_slopeLp_dilLp ha, gammaLp_eq ha]

/-- `T h = h`. -/
theorem reduceMap_hLp : reduceMap hLp = hLp := by
  rw [reduceMap_apply, inner_slopeLp_hLp, zero_smul, sub_zero]

/-! ## 두 폐포 조건의 동치 -/

/-- 제곱인수가 없는 `a` 들의 `D_a τ̄` 가 생성하는 공간. -/
noncomputable def squarefreeSpan : Submodule ℂ Hstar :=
  Submodule.span ℂ (dilLp '' {a : ℕ | Squarefree a})

/-- 포개지는 `𝒲_K` 들의 합집합은 부분공간이다. -/
theorem coe_iSup_W : ((⨆ K, W K : Submodule ℂ Hstar) : Set Hstar) = ⋃ K, (W K : Set Hstar) :=
  Submodule.coe_iSup_of_directed W W_mono.directed_le

theorem gammaLp_mem_iSup_W {a : ℕ} (ha : Squarefree a) : gammaLp a ∈ (⨆ K, W K) := by
  have hmem : gammaLp a ∈ W (a + 1) :=
    Submodule.subset_span ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr
      ⟨dvd_primorialFirst_of_squarefree ha, (primorialFirst_pos (a + 1)).ne'⟩), rfl⟩
  exact (le_iSup W (a + 1)) hmem

theorem reduceMap_mem_iSup_W {x : Hstar} (hx : x ∈ squarefreeSpan) :
    reduceMap x ∈ (⨆ K, W K) := by
  unfold squarefreeSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have ha' : Squarefree a := ha
    rw [reduceMap_dilLp (Nat.pos_of_ne_zero ha'.ne_zero)]
    exact gammaLp_mem_iSup_W ha'
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

theorem iSup_W_le_squarefreeSpan : (⨆ K, W K) ≤ squarefreeSpan := by
  refine iSup_le fun K => Submodule.span_le.mpr ?_
  rintro _ ⟨d, hd, rfl⟩
  have hd' := Nat.mem_divisors.mp (Finset.mem_coe.mp hd)
  have hsq : Squarefree d := (squarefree_primorialFirst K).squarefree_of_dvd hd'.1
  have hpos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have h1 : dilLp d ∈ squarefreeSpan := Submodule.subset_span ⟨d, hsq, rfl⟩
  have h2 : dilLp 1 ∈ squarefreeSpan := Submodule.subset_span ⟨1, squarefree_one, rfl⟩
  change gammaLp d ∈ squarefreeSpan
  rw [gammaLp_eq hpos]
  exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)

/-- **원고의 환원.** `h` 가 제곱인수 없는 `a` 들의 `D_a τ̄` 의 폐포 생성 공간에 속하는 것은
`h ∈ closure (⋃_{K ≥ 1} 𝒲_K)` 와 같다. -/
theorem mem_closure_squarefree_iff :
    hLp ∈ closure (squarefreeSpan : Set Hstar) ↔
      hLp ∈ closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar)) := by
  rw [← iUnion_W_eq, ← coe_iSup_W]
  constructor
  · intro h
    have h1 : reduceMap hLp ∈ reduceMap '' closure (squarefreeSpan : Set Hstar) :=
      mem_image_of_mem _ h
    have h2 := image_closure_subset_closure_image reduceMap.continuous h1
    rw [reduceMap_hLp] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨x, hx, rfl⟩
    exact reduceMap_mem_iSup_W hx
  · intro h
    exact closure_mono (fun x hx => iSup_W_le_squarefreeSpan hx) h

end Gear.PD.Ch2.RH

/-! ## 쓰인 공리 -/

