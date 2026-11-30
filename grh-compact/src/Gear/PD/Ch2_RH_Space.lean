-- HARNESS_TYPE: TYPE_2

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# 제4편 제1장 정의 7 의 대상과 정리 7(e), (f) 의 오른쪽 동치

원고의 대상을 그대로 적는다.

* `tauBar`: 중점 톱니 `τ̄` (정의 3 의 5).
* `gammaFn d`: 약수 잔차 `γ_d = D_d τ̄ - τ̄ / d`, `(D_d F)(r) = F(r / d)` (정의 7 의 3).
* `hFn`: 첫 칸 호라이즌 계단 `h = 𝟙(r > 1)`.
* `muStar`: `(0, ∞)` 위의 측도 `dr / r²`; `Hstar = L²((0, ∞), dr / r²)`.
* `primorialFirst K`: 처음 `K` 개 소수의 곱 `M_K`.
* `W K = span_ℂ {γ_d : d ∣ M_K}`, `dK K = inf_{u ∈ W K} ‖h - u‖`.

이 파일의 정리:

* `W_mono`, `dK_antitone`: 정리 7(e) 의 `𝒲_K ⊆ 𝒲_{K+1}`, `d_1 ≥ d_2 ≥ ⋯`.
* `tendsto_dK_zero_iff`: 정리 7(f) 의 오른쪽 동치 `Tendsto dK atTop (𝓝 0) ↔ h ∈ closure (⋃_{K ≥ 1} 𝒲_K)`.
-/

section

namespace Gear.PD.Ch2.RH

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ## 거리열과 폐포: 일반 보조정리 -/

/-- 포개지는 집합열에서 `Tendsto (fun K => infDist x (s K)) atTop (𝓝 0)` 은 `x` 가 합집합의 폐포에
속하는 것과 같다. -/
theorem tendsto_infDist_zero_iff_mem_closure_iUnion {α : Type*} [PseudoMetricSpace α]
    {s : ℕ → Set α} (hs : Monotone s) (hne : ∀ K, (s K).Nonempty) (x : α) :
    Tendsto (fun K => Metric.infDist x (s K)) atTop (𝓝 0) ↔ x ∈ closure (⋃ K, s K) := by
  constructor
  · intro h
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hev : ∀ᶠ K in atTop, Metric.infDist x (s K) < ε := h.eventually (gt_mem_nhds hε)
    obtain ⟨K, hK⟩ := hev.exists
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (hne K)).mp hK
    exact ⟨y, mem_iUnion.mpr ⟨K, hy⟩, hxy⟩
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp h ε hε
    obtain ⟨K₀, hK₀⟩ := mem_iUnion.mp hy
    refine ⟨K₀, fun K hK => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (hs hK hK₀)) hxy

/-! ## 원고의 대상 -/

/-- 중점 톱니 `τ̄`: 정수가 아닌 점에서 `t - ⌊t⌋`, 정수점에서 `1/2`. -/
noncomputable def tauBar (t : ℝ) : ℝ := if Int.fract t = 0 then 1 / 2 else Int.fract t

/-- 약수 잔차 `γ_d = D_d τ̄ - τ̄ / d`. -/
noncomputable def gammaFn (d : ℕ) (r : ℝ) : ℝ := tauBar (r / d) - tauBar r / d

/-- 첫 칸 호라이즌 계단 `h = 𝟙(r > 1)`. -/
noncomputable def hFn (r : ℝ) : ℝ := if 1 < r then 1 else 0

/-- 가중치 `1 / r²`. -/
noncomputable def dens (r : ℝ) : ℝ≥0 := Real.toNNReal ((r ^ 2)⁻¹)

/-- `(0, ∞)` 위의 측도 `dr / r²`. -/
noncomputable def muStar : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun r => (dens r : ℝ≥0∞)

/-- 기어 잔차 힐베르트 공간 `H_* = L²((0, ∞), dr / r²)`. -/
abbrev Hstar : Type := Lp ℂ 2 muStar

theorem tauBar_nonneg (t : ℝ) : 0 ≤ tauBar t := by
  unfold tauBar
  split_ifs
  · norm_num
  · exact Int.fract_nonneg t

theorem tauBar_le_one (t : ℝ) : tauBar t ≤ 1 := by
  unfold tauBar
  split_ifs
  · norm_num
  · exact (Int.fract_lt_one t).le

/-- 첫 칸 `0 < t < 1` 에서 `τ̄(t) = t`. -/
theorem tauBar_of_mem_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : tauBar t = t := by
  have h : Int.fract t = t := Int.fract_eq_self.mpr ⟨h0.le, h1⟩
  unfold tauBar
  rw [h, ite_eq_right h0.ne']

theorem measurable_tauBar : Measurable tauBar := by
  unfold tauBar
  exact Measurable.ite (measurableSet_eq_fun measurable_fract measurable_const) measurable_const
    measurable_fract

theorem measurable_gammaFn (d : ℕ) : Measurable (gammaFn d) := by
  unfold gammaFn
  exact (measurable_tauBar.comp (measurable_id.div_const _)).sub (measurable_tauBar.div_const _)

theorem measurable_hFn : Measurable hFn := by
  unfold hFn
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- 첫 칸 `0 < r < 1` 에서 `γ_d = 0` (`d ≥ 1`). -/
theorem gammaFn_eq_zero {d : ℕ} (hd : 0 < d) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    gammaFn d r = 0 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h2 : 0 < r / d := div_pos h0 hdpos
  have h3 : r / d < 1 := by
    rw [div_lt_one hdpos]
    linarith
  rw [gammaFn, tauBar_of_mem_Ioo h2 h3, tauBar_of_mem_Ioo h0 h1, sub_self]

theorem abs_gammaFn_le {d : ℕ} (hd : 0 < d) (r : ℝ) : |gammaFn d r| ≤ 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h1 := tauBar_nonneg (r / d)
  have h2 := tauBar_le_one (r / d)
  have h3 : 0 ≤ tauBar r / d := div_nonneg (tauBar_nonneg r) hdpos.le
  have h4 : tauBar r / d ≤ 1 := by
    rw [div_le_one hdpos]
    exact (tauBar_le_one r).trans hd'
  rw [gammaFn, abs_le]
  constructor <;> linarith

/-! ## `H_*` 의 원소 -/

theorem dens_coe (r : ℝ) : (dens r : ℝ≥0∞) = ENNReal.ofReal ((r ^ 2)⁻¹) := rfl

/-- `∫_1^∞ dr / r² < ∞`. -/
theorem muStar_Ici_one_lt_top : muStar (Ici (1 : ℝ)) < ∞ := by
  rw [muStar, withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hsub : Ici (1 : ℝ) ∩ Ioi 0 ⊆ Ioi (1 / 2) := fun x hx => by
    have h1 : (1 : ℝ) ≤ x := hx.1
    have h2 : (1 / 2 : ℝ) < x := by linarith
    exact h2
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have hint : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (1 / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  refine lt_of_le_of_lt (le_of_eq ?_) hint.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (1 / 2 : ℝ) < x := hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  rw [dens_coe, Real.rpow_neg hx0, Real.rpow_two]

instance : IsFiniteMeasure (muStar.restrict (Ici (1 : ℝ))) :=
  isFiniteMeasure_restrict.mpr muStar_Ici_one_lt_top.ne

/-- `muStar` 는 `(0, ∞)` 에 실려 있다. -/
theorem ae_muStar_pos : ∀ᵐ r ∂muStar, 0 < r :=
  (ae_restrict_mem measurableSet_Ioi).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- 유계이고 가측이며 첫 칸에서 `0` 인 함수는 `H_*` 에 속한다. -/
theorem memLp_of_bounded_of_zero {f : ℝ → ℂ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ r, ‖f r‖ ≤ C) (h0 : ∀ r, 0 < r → r < 1 → f r = 0) : MemLp f 2 muStar := by
  have h1 : MemLp f 2 (muStar.restrict (Ici 1)) :=
    MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have h2 : MemLp ((Ici (1 : ℝ)).indicator f) 2 muStar :=
    (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).mpr h1
  refine h2.ae_eq ?_
  filter_upwards [ae_muStar_pos] with r hr
  by_cases h : r ∈ Ici (1 : ℝ)
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h]
    exact (h0 r hr (not_le.mp h)).symm

theorem memLp_gamma {d : ℕ} (hd : 0 < d) : MemLp (fun r => (gammaFn d r : ℂ)) 2 muStar :=
  memLp_of_bounded_of_zero (Complex.continuous_ofReal.measurable.comp (measurable_gammaFn d)) 1
    (fun r => by simpa using abs_gammaFn_le hd r)
    (fun r h0 h1 => by simp [gammaFn_eq_zero hd h0 h1])

theorem memLp_h : MemLp (fun r => (hFn r : ℂ)) 2 muStar :=
  memLp_of_bounded_of_zero (Complex.continuous_ofReal.measurable.comp measurable_hFn) 1
    (fun r => by unfold hFn; split_ifs <;> simp)
    (fun r _ h1 => by simp [hFn, not_lt.mpr h1.le])

/-! ## 가중치와 `H_*` 의 내적 -/

theorem measurable_dens : Measurable dens :=
  measurable_real_toNNReal.comp (measurable_id.pow_const 2).inv

theorem dens_coe_real (r : ℝ) : ((dens r : ℝ≥0) : ℝ) = (r ^ 2)⁻¹ :=
  Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg r))

theorem dens_smul (r : ℝ) (z : ℂ) : dens r • z = (((r ^ 2)⁻¹ : ℝ) : ℂ) * z := by
  rw [NNReal.smul_def, Complex.real_smul, dens_coe_real]

/-- `H_*` 의 내적: `⟪g, f⟫ = ∫_0^∞ conj(g(r)) f(r) dr / r²`. -/
theorem inner_toLp_toLp {g f : ℝ → ℂ} (hg : MemLp g 2 muStar) (hf : MemLp f 2 muStar) :
    inner ℂ (hg.toLp g) (hf.toLp f)
      = ∫ r in Ioi (0 : ℝ), (((r ^ 2)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (g r) * f r) := by
  rw [L2.inner_def]
  have hae : (fun a : ℝ => inner ℂ ((hg.toLp g : ℝ → ℂ) a) ((hf.toLp f : ℝ → ℂ) a))
      =ᵐ[muStar] fun a => (starRingEnd ℂ) (g a) * f a := by
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with a h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, muStar, integral_withDensity_eq_integral_smul measurable_dens]
  simp_rw [dens_smul]

/-- `γ_d ∈ H_*` (`d = 0` 에서는 `0` 으로 둔다; 약수는 모두 `d ≥ 1` 이다). -/
noncomputable def gammaLp (d : ℕ) : Hstar :=
  if hd : 0 < d then (memLp_gamma hd).toLp _ else 0

/-- `h ∈ H_*`. -/
noncomputable def hLp : Hstar := memLp_h.toLp _

/-! ## 바깥 잔차 공간과 거리열 -/

/-- 처음 `K` 개 소수의 곱 `M_K`. -/
noncomputable def primorialFirst (K : ℕ) : ℕ := ∏ i ∈ Finset.range K, Nat.nth Nat.Prime i

theorem primorialFirst_pos (K : ℕ) : 0 < primorialFirst K :=
  Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

theorem primorialFirst_dvd_succ (K : ℕ) : primorialFirst K ∣ primorialFirst (K + 1) := by
  unfold primorialFirst
  rw [Finset.prod_range_succ]
  exact dvd_mul_right _ _

/-- 바깥 잔차 공간 `𝒲_K = span_ℂ {γ_d : d ∣ M_K}`. -/
noncomputable def W (K : ℕ) : Submodule ℂ Hstar :=
  Submodule.span ℂ (gammaLp '' (↑(primorialFirst K).divisors : Set ℕ))

/-- 거리 `d_K = inf_{u ∈ 𝒲_K} ‖h - u‖`. -/
noncomputable def dK (K : ℕ) : ℝ := ⨅ u : W K, ‖hLp - (u : Hstar)‖

/-- 정리 7(e): `𝒲_K ⊆ 𝒲_{K+1}`. -/
theorem W_mono : Monotone W := by
  refine monotone_nat_of_le_succ fun K => Submodule.span_mono (image_mono ?_)
  exact_mod_cast
    Nat.divisors_subset_of_dvd (primorialFirst_pos (K + 1)).ne' (primorialFirst_dvd_succ K)

theorem dK_eq_infDist (K : ℕ) : dK K = Metric.infDist hLp (W K : Set Hstar) := by
  rw [Metric.infDist_eq_iInf]
  simp only [dK, dist_eq_norm]
  rfl

/-- 정리 7(e): `d_1 ≥ d_2 ≥ ⋯`. -/
theorem dK_antitone : Antitone dK := by
  intro K L hKL
  rw [dK_eq_infDist, dK_eq_infDist]
  exact Metric.infDist_le_infDist_of_subset (W_mono hKL) ⟨0, (W K).zero_mem⟩

theorem dK_nonneg (K : ℕ) : 0 ≤ dK K := by
  rw [dK_eq_infDist]
  exact Metric.infDist_nonneg

theorem iUnion_W_eq :
    (⋃ K, (W K : Set Hstar)) = ⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar) := by
  ext x
  simp only [mem_iUnion, mem_Ici, exists_prop]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K + 1, Nat.le_add_left 1 K, W_mono (Nat.le_succ K) hK⟩
  · rintro ⟨K, _, hK⟩
    exact ⟨K, hK⟩

/-- **정리 7(f) 의 오른쪽 동치.** `Tendsto dK atTop (𝓝 0) ↔ h ∈ closure (⋃_{K ≥ 1} 𝒲_K)`. -/
theorem tendsto_dK_zero_iff :
    Tendsto dK atTop (𝓝 0) ↔ hLp ∈ closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar)) := by
  have h := tendsto_infDist_zero_iff_mem_closure_iUnion (s := fun K => (W K : Set Hstar))
    (fun K L hKL => W_mono hKL) (fun K => ⟨0, (W K).zero_mem⟩) hLp
  rw [← iUnion_W_eq, ← h]
  have hfun : dK = fun K => Metric.infDist hLp (W K : Set Hstar) := funext dK_eq_infDist
  rw [hfun]

end Gear.PD.Ch2.RH

/-! ## 쓰인 공리 -/

