-- HARNESS_TYPE: TYPE_2

import Mathlib.Topology.Order.MonotoneConvergence
import Gear.PD.Ch2_RH

/-!
# 제2편 1장: 거리열의 가장 큰 아랫계와 수직 꼴의 조임 부등식

`Tendsto dK atTop (𝓝 0)` 을 순서의 말로 옮기고, `BaezDuarteNecessity` 의 수직 꼴에
나오는 내적 `⟪h, g⟫` 를 거리열로 누르는 부등식을 적는다.

## 증명하는 것

* `zero_mem_lowerBounds_range_dK`, `bddBelow_range_dK`: `0` 은 거리열의 값들의 아랫계이다.
* `tendsto_dK_ciInf`: 조건 없이 `Tendsto dK atTop (𝓝 (⨅ K, dK K))` 이다.
* `isGLB_range_dK_zero_of_forall_exists_lt`: `∀ ε > 0, ∃ K, dK K < ε` 이면 `IsGLB (Set.range dK) 0` 이다.
* `tendsto_dK_zero_iff_forall_exists_lt`, `isGLB_range_dK_zero_iff_tendsto`, `ciInf_dK_eq_zero_iff`: 네 조건
  `Tendsto dK atTop (𝓝 0)`, `∀ ε > 0, ∃ K, dK K < ε`, `IsGLB (Set.range dK) 0`, `⨅ K, dK K = 0` 은 서로 같다.
* `riemannHypothesis_of_forall_exists_lt`, `riemannHypothesis_of_isGLB`, `riemannHypothesis_of_ciInf_eq_zero`:
  그 조건들 각각에서 `RiemannHypothesis` 가 나온다. `ciInf_dK_pos_of_not_riemannHypothesis` 는 그 대우이다.
* `norm_inner_hLp_le_of_orthogonal_W`: `𝒲_K` 에 수직인 `g` 에서 `‖⟪g, h⟫‖ ≤ ‖g‖ · d_K` 이다.
* `norm_inner_hLp_le_dK_mul_norm`, `norm_inner_hLp_le_ciInf_mul_norm`: 제곱인수 없는 모든 `a` 에서 `D_a τ̄` 에
  수직인 `g` 에서 `‖⟪h, g⟫‖ ≤ d_K · ‖g‖` 이고 (모든 `K`), 따라서 `‖⟪h, g⟫‖ ≤ (⨅ K, dK K) · ‖g‖` 이다.
* `inner_probeLp_gammaLp_eq_mellin`, `inv_norm_le_norm_probeLp_mul_dK`: 시험 함수와 `γ_d` 의 내적은 `γ_d` 의
  멜린 적분이다. 영점에서는 `mellin_gamma_eq_zero` 로 그 적분이 `0` 이어서, 위의 부등식이
  `1 / ‖ρ‖ ≤ ‖g_ρ‖ · d_K` 를 준다.
* `baezDuarteNecessity_iff_ciInf`: `BaezDuarteNecessity` 는 「`RiemannHypothesis` 이면 `⨅ K, dK K = 0`」 과 같다.


-/

section

namespace Gear.PD.Ch2.RH

open Filter Topology Set MeasureTheory

/-! ## 거리열의 아랫계 -/

/-- `0` 은 거리열의 값들의 아랫계이다. -/
theorem zero_mem_lowerBounds_range_dK : (0 : ℝ) ∈ lowerBounds (Set.range dK) := by
  rintro _ ⟨K, rfl⟩
  exact dK_nonneg K

/-- 거리열의 값들은 아래로 유계이다. -/
theorem bddBelow_range_dK : BddBelow (Set.range dK) :=
  ⟨0, zero_mem_lowerBounds_range_dK⟩

/-- 거리열의 값들의 가장 큰 아랫계는 `⨅ K, dK K` 이다. -/
theorem isGLB_range_dK : IsGLB (Set.range dK) (⨅ K, dK K) :=
  isGLB_ciInf bddBelow_range_dK

theorem ciInf_dK_nonneg : 0 ≤ ⨅ K, dK K :=
  le_ciInf dK_nonneg

theorem ciInf_dK_le (K : ℕ) : ⨅ L, dK L ≤ dK K :=
  ciInf_le bddBelow_range_dK K

/-- 조건 없이 성립한다: `Tendsto dK atTop (𝓝 (⨅ K, dK K))`. -/
theorem tendsto_dK_ciInf : Tendsto dK atTop (𝓝 (⨅ K, dK K)) :=
  tendsto_atTop_ciInf dK_antitone bddBelow_range_dK

/-! ## `Tendsto dK atTop (𝓝 0)` 의 네 꼴 -/

/-- 거리열에 임의로 작은 값이 있으면 `0` 이 그 값들의 가장 큰 아랫계이다. -/
theorem isGLB_range_dK_zero_of_forall_exists_lt (h : ∀ ε > 0, ∃ K : ℕ, dK K < ε) :
    IsGLB (Set.range dK) 0 := by
  refine ⟨zero_mem_lowerBounds_range_dK, fun b hb => not_lt.mp fun hlt => ?_⟩
  obtain ⟨K, hK⟩ := h b hlt
  exact absurd (hb (Set.mem_range_self K)) (not_le.mpr hK)

theorem isGLB_range_dK_zero_iff_tendsto :
    IsGLB (Set.range dK) 0 ↔ Tendsto dK atTop (𝓝 0) :=
  ⟨fun h => tendsto_atTop_isGLB dK_antitone h, fun h => isGLB_of_tendsto_atTop dK_antitone h⟩

theorem tendsto_dK_zero_iff_forall_exists_lt :
    Tendsto dK atTop (𝓝 0) ↔ ∀ ε > 0, ∃ K : ℕ, dK K < ε := by
  constructor
  · intro h ε hε
    exact ((tendsto_order.1 h).2 ε hε).exists
  · intro h
    exact tendsto_atTop_isGLB dK_antitone (isGLB_range_dK_zero_of_forall_exists_lt h)

theorem ciInf_dK_eq_zero_iff : (⨅ K, dK K) = 0 ↔ Tendsto dK atTop (𝓝 0) := by
  constructor
  · intro h
    rw [← h]
    exact tendsto_dK_ciInf
  · intro h
    exact tendsto_nhds_unique tendsto_dK_ciInf h

/-- `IsGLB (Set.range dK) 0` 이면 `RiemannHypothesis` 이다. -/
theorem riemannHypothesis_of_isGLB (h : IsGLB (Set.range dK) 0) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_dK (isGLB_range_dK_zero_iff_tendsto.mp h)

/-- 거리열에 임의로 작은 값이 있으면 `RiemannHypothesis` 이다. -/
theorem riemannHypothesis_of_forall_exists_lt (h : ∀ ε > 0, ∃ K : ℕ, dK K < ε) :
    RiemannHypothesis :=
  riemannHypothesis_of_isGLB (isGLB_range_dK_zero_of_forall_exists_lt h)

/-- `⨅ K, dK K = 0` 이면 `RiemannHypothesis` 이다. -/
theorem riemannHypothesis_of_ciInf_eq_zero (h : (⨅ K, dK K) = 0) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_dK (ciInf_dK_eq_zero_iff.mp h)

/-- 대우: `RiemannHypothesis` 가 거짓이면 거리열의 가장 큰 아랫계는 양수이다. -/
theorem ciInf_dK_pos_of_not_riemannHypothesis (h : ¬RiemannHypothesis) : 0 < ⨅ K, dK K :=
  lt_of_le_of_ne ciInf_dK_nonneg fun h0 => h (riemannHypothesis_of_ciInf_eq_zero h0.symm)

/-- `BaezDuarteNecessity` 는 「`RiemannHypothesis` 이면 `⨅ K, dK K = 0`」 과 같다. -/
theorem baezDuarteNecessity_iff_ciInf :
    BaezDuarteNecessity ↔ (RiemannHypothesis → (⨅ K, dK K) = 0) := by
  unfold BaezDuarteNecessity
  rw [mem_closure_squarefree_iff, ← tendsto_dK_zero_iff, ← ciInf_dK_eq_zero_iff]

/-! ## 수직 꼴의 조임 부등식 -/

/-- **조임 부등식.** `𝒲_K` 에 수직인 `g` 에서 `‖⟪g, h⟫‖ ≤ ‖g‖ · d_K` 이다
(`⟪g, h⟫ = ⟪g, h - u⟫` 에 코시–슈바르츠를 쓰고 `u ∈ 𝒲_K` 에 대해 아랫계를 잡는다). -/
theorem norm_inner_hLp_le_of_orthogonal_W {K : ℕ} {g : Hstar}
    (hg : ∀ u ∈ W K, inner ℂ g u = 0) : ‖inner ℂ g hLp‖ ≤ ‖g‖ * dK K := by
  have key : ∀ u : W K, ‖inner ℂ g hLp‖ ≤ ‖g‖ * ‖hLp - (u : Hstar)‖ := by
    intro u
    have h1 : inner ℂ g (hLp - (u : Hstar)) = inner ℂ g hLp := by
      rw [inner_sub_right, hg u u.2, sub_zero]
    rw [← h1]
    exact norm_inner_le_norm g (hLp - (u : Hstar))
  rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
  · have hg0 : g = 0 := norm_eq_zero.mp h0.symm
    simp [hg0]
  · have hne : ‖g‖ ≠ 0 := hpos.ne'
    have hle : ‖inner ℂ g hLp‖ / ‖g‖ ≤ dK K := by
      unfold dK
      refine le_ciInf fun u => ?_
      rw [div_le_iff₀ hpos, mul_comm]
      exact key u
    calc ‖inner ℂ g hLp‖ = ‖g‖ * (‖inner ℂ g hLp‖ / ‖g‖) := by field_simp
      _ ≤ ‖g‖ * dK K := mul_le_mul_of_nonneg_left hle hpos.le

/-- 제곱인수 없는 모든 `a` 에서 `D_a τ̄` 에 수직인 벡터는 `𝒲_K` 의 원소에 수직이다. -/
theorem inner_eq_zero_of_mem_W {g : Hstar}
    (hg : ∀ a : ℕ, Squarefree a → inner ℂ (dilLp a) g = 0) {K : ℕ} {u : Hstar} (hu : u ∈ W K) :
    inner ℂ u g = 0 :=
  inner_eq_zero_of_mem_squarefreeSpan hg (iSup_W_le_squarefreeSpan (le_iSup W K hu))

/-- **수직 꼴의 조임 부등식.** 제곱인수 없는 모든 `a` 에서 `D_a τ̄` 에 수직인 `g` 에서, 모든 `K` 에 대해
`‖⟪h, g⟫‖ ≤ d_K · ‖g‖` 이다. `BaezDuarteNecessity` 의 수직 꼴의 결론 `⟪h, g⟫ = 0` 은 왼쪽이 `0` 이라는
것이다. -/
theorem norm_inner_hLp_le_dK_mul_norm {g : Hstar}
    (hg : ∀ a : ℕ, Squarefree a → inner ℂ (dilLp a) g = 0) (K : ℕ) :
    ‖inner ℂ hLp g‖ ≤ dK K * ‖g‖ := by
  have h := norm_inner_hLp_le_of_orthogonal_W (K := K) (g := g) fun u hu =>
    inner_eq_zero_symm.mp (inner_eq_zero_of_mem_W hg hu)
  rw [norm_inner_symm, mul_comm]
  exact h

/-- 같은 `g` 에서 `‖⟪h, g⟫‖ ≤ (⨅ K, dK K) · ‖g‖` 이다. -/
theorem norm_inner_hLp_le_ciInf_mul_norm {g : Hstar}
    (hg : ∀ a : ℕ, Squarefree a → inner ℂ (dilLp a) g = 0) :
    ‖inner ℂ hLp g‖ ≤ (⨅ K, dK K) * ‖g‖ := by
  rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
  · have hg0 : g = 0 := norm_eq_zero.mp h0.symm
    simp [hg0]
  · have hne : ‖g‖ ≠ 0 := hpos.ne'
    have hle : ‖inner ℂ hLp g‖ / ‖g‖ ≤ ⨅ K, dK K := by
      refine le_ciInf fun K => ?_
      rw [div_le_iff₀ hpos]
      exact norm_inner_hLp_le_dK_mul_norm hg K
    calc ‖inner ℂ hLp g‖ = ‖inner ℂ hLp g‖ / ‖g‖ * ‖g‖ := by field_simp
      _ ≤ (⨅ K, dK K) * ‖g‖ := mul_le_mul_of_nonneg_right hle hpos.le

/-- `⨅ K, dK K = 0` 이면 수직 꼴의 결론이 (`RiemannHypothesis` 를 가정하지 않고) 선다. -/
theorem inner_hLp_eq_zero_of_ciInf_eq_zero (h0 : (⨅ K, dK K) = 0) {g : Hstar}
    (hg : ∀ a : ℕ, Squarefree a → inner ℂ (dilLp a) g = 0) : inner ℂ hLp g = 0 := by
  have h := norm_inner_hLp_le_ciInf_mul_norm hg
  rw [h0, zero_mul] at h
  exact norm_le_zero_iff.mp h

/-! ## 시험 함수와 멜린 적분 -/

/-- 시험 함수 `g_ρ` 와 `γ_d` 의 내적은 `γ_d` 의 멜린 적분이다 (영점이 아니어도 된다). -/
theorem inner_probeLp_gammaLp_eq_mellin {ρ : ℂ} (hρ : 1 / 2 < ρ.re) {d : ℕ} (hd : 0 < d) :
    inner ℂ (probeLp hρ) (gammaLp d) = mellin (fun t : ℝ => ((gammaFn d t : ℝ) : ℂ)) (-ρ) := by
  have h1 : gammaLp d = (memLp_gamma hd).toLp _ := dite_eq_left hd
  rw [h1, inner_probeLp_toLp hρ (memLp_gamma hd), setIntegral_Ioi_one_gamma ρ hd]

/-- 영점 `ρ` (`1/2 < Re ρ < 1`) 에서는 `mellin_gamma_eq_zero` 로 시험 함수가 `𝒲_K` 에 수직이고, 조임 부등식이
`1 / ‖ρ‖ ≤ ‖g_ρ‖ · d_K` 를 준다 (`zero_barrier_dK` 의 제곱하기 전 꼴). -/
theorem inv_norm_le_norm_probeLp_mul_dK {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (K : ℕ) : 1 / ‖ρ‖ ≤ ‖probeLp hρ‖ * dK K := by
  have h := norm_inner_hLp_le_of_orthogonal_W (K := K) (g := probeLp hρ) fun u hu =>
    inner_probeLp_of_mem_W hζ hρ h1 hu
  rwa [inner_probeLp_hLp hρ, norm_div, norm_one] at h

end Gear.PD.Ch2.RH

/-! ## 쓰인 공리 -/

