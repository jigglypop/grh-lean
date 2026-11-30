-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH_MellinL1L2
import Gear.PD.Ch2_RH_InfimumGap

/-!
# 제2장: 바에즈–두아르테 잔차의 임계선 꼴

`h = 𝟙(r > 1)` 과 약수 잔차 `γ_d` 의 유한 결합의 잔차를 멜린–플랑슈렐 등거리로 임계선 `s(ξ) = 1/2 + 2π i ξ` 위의
적분으로 옮기고, `BaezDuarteNecessity` 를 임계선 위의 `ζ` 근사 명제 `CriticalLineZetaApprox` 로 바꾼다. 이름공간은
`Gear.PD.Ch2.RH.BaezDuarte` 이다.

* `residualMellin S c ξ = s⁻¹ (1 + ζ(s) ∑_{d ∈ S} c_d (d^{-s} - d^{-1}))`.
* `mellinPlancherel_residual_ae`: 거의 모든 `ξ` 에서 `mellinPlancherel (h - ∑_{d ∈ S} c_d γ_d) (ξ) = residualMellin S c ξ`.
* `norm_residual_sq_eq_integral`: `‖h - ∑_{d ∈ S} c_d γ_d‖² = ∫ ‖residualMellin S c ξ‖² dξ`.
* `dK_le_norm_residual`: `S` 의 모든 원소가 `M_K` 를 나누면 `d_K ≤ ‖h - ∑_{d ∈ S} c_d γ_d‖`.
  `exists_forall_dvd_primorialFirst`: 제곱인수 없는 수의 유한집합은 어떤 `M_K` 의 약수들이다.
* `CriticalLineZetaApprox`: 모든 `ε > 0` 에서 제곱인수 없는 유한집합 `S` 와 계수 `c` 가 있어
  `∫ ‖residualMellin S c ξ‖² dξ < ε`.
* `criticalLineZetaApprox_iff_tendsto_dK`: `CriticalLineZetaApprox ↔ Tendsto dK atTop (𝓝 0)`.
  `riemannHypothesis_of_criticalLineZetaApprox`: `CriticalLineZetaApprox → RiemannHypothesis`.
* `baezDuarteNecessity_iff_criticalLineZetaApprox`:
  `BaezDuarteNecessity ↔ (RiemannHypothesis → CriticalLineZetaApprox)`.
  `baezDuarteNecessity_of_criticalLineApprox`: `(RiemannHypothesis → CriticalLineZetaApprox) → BaezDuarteNecessity`.
-/

section

namespace Gear.PD.Ch2.RH.BaezDuarte

open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.MellinPlancherel MeasureTheory Filter Topology

/-! ## 임계선 위의 잔차 꼴 -/

/-- 임계선 위의 잔차 꼴 `s⁻¹ (1 + ζ(s) ∑_{d ∈ S} c_d (d^{-s} - d^{-1}))`, `s = critLine ξ`. -/
noncomputable def residualMellin (S : Finset ℕ) (c : ℕ → ℂ) (ξ : ℝ) : ℂ :=
  1 / critLine ξ * (1 + riemannZeta (critLine ξ) *
    ∑ d ∈ S, c d * ((d : ℂ) ^ (-critLine ξ) - (d : ℂ)⁻¹))

theorem critLine_ne_zero (ξ : ℝ) : critLine ξ ≠ 0 := by
  intro h
  have h1 := critLine_re ξ
  rw [h, Complex.zero_re] at h1
  norm_num at h1

/-- `d = 0` 을 포함한 모든 `d` 에서 `M(γ_d)(ξ) = (d^{-s} - d^{-1}) · (-ζ(s) / s)` (거의 모든 `ξ`). -/
theorem mellinPlancherel_gammaLp_ae (d : ℕ) :
    (mellinPlancherel (gammaLp d) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
      ((d : ℂ) ^ (-critLine ξ) - (d : ℂ)⁻¹) * (-riemannZeta (critLine ξ) / critLine ξ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : gammaLp 0 = 0 := by simp [gammaLp]
    rw [h0, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
    rw [hξ, Pi.zero_apply, Nat.cast_zero,
      Complex.zero_cpow (neg_ne_zero.mpr (critLine_ne_zero ξ)), inv_zero, sub_zero, zero_mul]
  · exact mellinPlancherel_gammaLp hd

/-- 유한 결합 `∑_{d ∈ S} c_d γ_d` 의 멜린–플랑슈렐 상. -/
theorem mellinPlancherel_sum_ae (S : Finset ℕ) (c : ℕ → ℂ) :
    (mellinPlancherel (∑ d ∈ S, c d • gammaLp d) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
      ∑ d ∈ S, c d * (((d : ℂ) ^ (-critLine ξ) - (d : ℂ)⁻¹) *
        (-riemannZeta (critLine ξ) / critLine ξ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
    rw [hξ, Pi.zero_apply, Finset.sum_empty]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c a • mellinPlancherel (gammaLp a))
        (mellinPlancherel (∑ d ∈ S, c d • gammaLp d)),
      Lp.coeFn_smul (c a) (mellinPlancherel (gammaLp a)), mellinPlancherel_gammaLp_ae a, ih]
      with ξ h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert ha, smul_eq_mul]

/-- 거의 모든 `ξ` 에서 `mellinPlancherel (h - ∑_{d ∈ S} c_d γ_d) (ξ) = residualMellin S c ξ`. -/
theorem mellinPlancherel_residual_ae (S : Finset ℕ) (c : ℕ → ℂ) :
    (mellinPlancherel (hLp - ∑ d ∈ S, c d • gammaLp d) : ℝ → ℂ) =ᵐ[volume]
      residualMellin S c := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (mellinPlancherel hLp) (mellinPlancherel (∑ d ∈ S, c d • gammaLp d)),
    mellinPlancherel_hLp, mellinPlancherel_sum_ae S c] with ξ h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, residualMellin]
  have hs := critLine_ne_zero ξ
  have key : ∑ d ∈ S, c d * (((d : ℂ) ^ (-critLine ξ) - (d : ℂ)⁻¹) *
        (-riemannZeta (critLine ξ) / critLine ξ))
      = (-riemannZeta (critLine ξ) / critLine ξ) *
          ∑ d ∈ S, c d * ((d : ℂ) ^ (-critLine ξ) - (d : ℂ)⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [key]
  field_simp
  ring

theorem norm_sq_eq_integral_Lp (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖F‖ ^ 2 = ∫ ξ, ‖F ξ‖ ^ 2 := by
  have h := norm_toLp_sq (Lp.memLp F)
  rwa [Lp.toLp_coeFn] at h

/-- **잔차 노름의 임계선 꼴.** `‖h - ∑_{d ∈ S} c_d γ_d‖² = ∫ ‖residualMellin S c ξ‖² dξ`. -/
theorem norm_residual_sq_eq_integral (S : Finset ℕ) (c : ℕ → ℂ) :
    ‖hLp - ∑ d ∈ S, c d • gammaLp d‖ ^ 2 = ∫ ξ, ‖residualMellin S c ξ‖ ^ 2 := by
  rw [← norm_mellinPlancherel, norm_sq_eq_integral_Lp]
  refine integral_congr_ae ?_
  filter_upwards [mellinPlancherel_residual_ae S c] with ξ hξ
  rw [hξ]

/-! ## 거리열과의 비교 -/

/-- `S` 의 모든 원소가 `M_K` 를 나누면 `d_K ≤ ‖h - ∑_{d ∈ S} c_d γ_d‖`. -/
theorem dK_le_norm_residual (K : ℕ) (S : Finset ℕ) (c : ℕ → ℂ)
    (hS : ∀ d ∈ S, d ∣ primorialFirst K) : dK K ≤ ‖hLp - ∑ d ∈ S, c d • gammaLp d‖ := by
  have hmem : ∑ d ∈ S, c d • gammaLp d ∈ W K :=
    Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨d, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hS d hd, (primorialFirst_pos K).ne'⟩), rfl⟩)
  rw [dK_eq_infDist, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hmem

theorem primorialFirst_dvd_of_le {a b : ℕ} (h : a ≤ b) : primorialFirst a ∣ primorialFirst b := by
  induction b, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih => exact ih.trans (primorialFirst_dvd_succ n)

/-- 제곱인수 없는 수의 유한집합은 어떤 `M_K` 의 약수들이다. -/
theorem exists_forall_dvd_primorialFirst (S : Finset ℕ) (hS : ∀ d ∈ S, Squarefree d) :
    ∃ K, ∀ d ∈ S, d ∣ primorialFirst K :=
  ⟨S.sup fun d => d + 1, fun d hd =>
    (dvd_primorialFirst_of_squarefree (hS d hd)).trans
      (primorialFirst_dvd_of_le (Finset.le_sup (f := fun d => d + 1) hd))⟩

/-- 제곱인수 없는 유한집합 `S` 에서 `d_K ≤ ‖h - ∑_{d ∈ S} c_d γ_d‖` 인 `K` 가 있다. -/
theorem exists_dK_le_norm_residual (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ d ∈ S, Squarefree d) :
    ∃ K, dK K ≤ ‖hLp - ∑ d ∈ S, c d • gammaLp d‖ := by
  obtain ⟨K, hK⟩ := exists_forall_dvd_primorialFirst S hS
  exact ⟨K, dK_le_norm_residual K S c hK⟩

/-! ## 임계선 위의 `ζ` 근사 명제 -/

/-- **임계선 위의 `ζ` 근사 명제.** 모든 `ε > 0` 에서 제곱인수 없는 유한집합 `S` 와 계수 `c` 가 있어
`∫ ‖s⁻¹ (1 + ζ(s) ∑_{d ∈ S} c_d (d^{-s} - d^{-1}))‖² dξ < ε` 이다. -/
def CriticalLineZetaApprox : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset ℕ) (c : ℕ → ℂ), (∀ d ∈ S, Squarefree d) ∧
    ∫ ξ, ‖residualMellin S c ξ‖ ^ 2 < ε

theorem tendsto_dK_of_criticalLineZetaApprox (h : CriticalLineZetaApprox) :
    Tendsto dK atTop (𝓝 0) := by
  rw [tendsto_dK_zero_iff_forall_exists_lt]
  intro ε hε
  obtain ⟨S, c, hsq, hint⟩ := h (ε ^ 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_dK_le_norm_residual S c hsq
  refine ⟨K, lt_of_le_of_lt hK ?_⟩
  rw [← norm_residual_sq_eq_integral] at hint
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp hint

theorem criticalLineZetaApprox_of_tendsto_dK (h : Tendsto dK atTop (𝓝 0)) :
    CriticalLineZetaApprox := by
  intro ε hε
  rw [tendsto_dK_zero_iff_forall_exists_lt] at h
  obtain ⟨K, hK⟩ := h (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  rw [dK_eq_infDist] at hK
  obtain ⟨u, hu, hdist⟩ := (Metric.infDist_lt_iff ⟨0, (W K).zero_mem⟩).mp hK
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hu
  have hsupp : ∀ d ∈ l.support, d ∣ primorialFirst K := fun d hd =>
    Nat.dvd_of_mem_divisors (Finset.mem_coe.mp ((Finsupp.mem_supported ℂ l).mp hl hd))
  refine ⟨l.support, l, fun d hd => (squarefree_primorialFirst K).squarefree_of_dvd (hsupp d hd), ?_⟩
  have hsum : Finsupp.linearCombination ℂ gammaLp l = ∑ d ∈ l.support, l d • gammaLp d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← norm_residual_sq_eq_integral, ← hsum, ← Real.sq_sqrt hε.le]
  rw [dist_eq_norm] at hdist
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg ε) two_ne_zero).mpr hdist

/-- `CriticalLineZetaApprox ↔ Tendsto dK atTop (𝓝 0)`. -/
theorem criticalLineZetaApprox_iff_tendsto_dK :
    CriticalLineZetaApprox ↔ Tendsto dK atTop (𝓝 0) :=
  ⟨tendsto_dK_of_criticalLineZetaApprox, criticalLineZetaApprox_of_tendsto_dK⟩

theorem riemannHypothesis_of_criticalLineZetaApprox (h : CriticalLineZetaApprox) :
    RiemannHypothesis :=
  riemannHypothesis_of_tendsto_dK (tendsto_dK_of_criticalLineZetaApprox h)

/-! ## `BaezDuarteNecessity` 의 임계선 꼴 -/

theorem baezDuarteNecessity_iff_tendsto_dK :
    BaezDuarteNecessity ↔ (RiemannHypothesis → Tendsto dK atTop (𝓝 0)) := by
  unfold BaezDuarteNecessity
  rw [mem_closure_squarefree_iff, ← tendsto_dK_zero_iff]

/-- `BaezDuarteNecessity ↔ (RiemannHypothesis → CriticalLineZetaApprox)`. -/
theorem baezDuarteNecessity_iff_criticalLineZetaApprox :
    BaezDuarteNecessity ↔ (RiemannHypothesis → CriticalLineZetaApprox) := by
  rw [baezDuarteNecessity_iff_tendsto_dK, criticalLineZetaApprox_iff_tendsto_dK]

/-- `(RiemannHypothesis → CriticalLineZetaApprox) → BaezDuarteNecessity`. -/
theorem baezDuarteNecessity_of_criticalLineApprox
    (h : RiemannHypothesis → CriticalLineZetaApprox) : BaezDuarteNecessity :=
  baezDuarteNecessity_iff_criticalLineZetaApprox.mpr h

end Gear.PD.Ch2.RH.BaezDuarte

/-! ## 쓰인 공리 -/

