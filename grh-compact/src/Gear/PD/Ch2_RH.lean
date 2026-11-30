-- HARNESS_TYPE: TYPE_2

import Mathlib.NumberTheory.LSeries.Nonvanishing
import Gear.PD.Ch2_RH_Bridge
import Gear.PD.Ch2_RH_Reduction

/-!
# 제4편 제1장 정리 7(f): Mathlib 의 `RiemannHypothesis` 와의 연결과 바에즈–두아르테 조건

## 증명하는 것

* `riemannHypothesis_iff_strip`: 원고의 왼쪽 진술 「`ζ(ρ) = 0`, `0 < Re ρ < 1` 이면 `Re ρ = 1/2`」 는
  Mathlib 의 `RiemannHypothesis` 와 동치이다. `Re s ≥ 1` 에서 영점이 없다는 것
  (`riemannZeta_ne_zero_of_one_le_re`) 과 `Re s ≤ 0` 의 영점이 자명한 영점뿐이라는 것
  (`riemannZeta_eq_zero_iff_of_re_nonpos`) 을 쓴다.
* `riemannHypothesis_of_tendsto_dK`: 정리 7(f) 의 `⟸`,
  `Tendsto dK atTop (𝓝 0) → RiemannHypothesis`.
* `bridge_of_baezDuarteNecessity`: 아래의 `BaezDuarteNecessity` 가 주어지면 정리 7(f) 의 세 조건이
  모두 동치이다.
* `baezDuarteNecessity_iff_orthogonal`: `BaezDuarteNecessity` 는 다음 진술과 동치이다.
  「`RiemannHypothesis` 이면, 제곱인수 없는 모든 `a` 에서 `D_a τ̄` 에 수직인 `g ∈ H_*` 는 `h` 에도 수직이다.」

-/

section

namespace Gear.PD.Ch2.RH

open Filter Topology Set

/-- `Re ρ ≤ 0` 의 영점은 자명한 영점이다. 함수방정식 `riemannZeta_one_sub` 를 `1 - ρ` 에 쓰면
`ζ(1 - ρ)`, `Γ(1 - ρ)` 는 `0` 이 아니므로 `cos(π (1 - ρ) / 2) = 0` 이고, 따라서 `ρ = -2k` 이다. -/
theorem trivial_of_riemannZeta_eq_zero_of_re_nonpos {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (hre : ρ.re ≤ 0) : ∃ n : ℕ, ρ = -2 * (n + 1) := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hζ
    norm_num at hζ
  have hs : ∀ n : ℕ, (1 - ρ) ≠ -n := by
    intro n h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h'
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs1 : (1 - ρ) ≠ 1 := by
    intro h
    exact hρ0 (by linear_combination -h)
  have hfe := riemannZeta_one_sub hs hs1
  rw [sub_sub_cancel, hζ] at hfe
  have hz1 : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hg : Complex.Gamma (1 - ρ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi : (2 * (Real.pi : ℂ)) ^ (-(1 - ρ)) ≠ 0 := by
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hcos : Complex.cos (Real.pi * (1 - ρ) / 2) = 0 := by
    by_contra hc
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hg) hc) hz1)
      hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hρk : ρ = -2 * (k : ℂ) := by
    have h2 : (Real.pi : ℂ) * (1 - ρ) = (Real.pi : ℂ) * (2 * k + 1) := by
      linear_combination 2 * hk
    have h3 := mul_left_cancel₀ hpi0 h2
    linear_combination -h3
  have hkre : ρ.re = -2 * (k : ℝ) := by
    rw [hρk]
    simp
  have hk0 : (0 : ℤ) ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkne : k ≠ 0 := by
    rintro rfl
    exact hρ0 (by simpa using hρk)
  refine ⟨(k - 1).toNat, ?_⟩
  have hk1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hk1' : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) hk1
    push_cast at this
    exact this
  rw [hρk, hk1']
  ring

/-- 원고의 왼쪽 진술과 Mathlib 의 `RiemannHypothesis` 는 동치이다. -/
theorem riemannHypothesis_iff_strip :
    RiemannHypothesis ↔
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  constructor
  · intro hRH ρ hζ h0 h1
    refine hRH ρ hζ ?_ ?_
    · rintro ⟨n, hn⟩
      have hre : ρ.re = -2 * ((n : ℝ) + 1) := by
        rw [hn]
        simp
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro hone
      have hre : ρ.re = 1 := by
        rw [hone]
        simp
      linarith
  · intro hS ρ hζ htriv _
    have hlt : ρ.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
    have hpos : 0 < ρ.re := by
      by_contra hle
      exact htriv (trivial_of_riemannZeta_eq_zero_of_re_nonpos hζ (not_lt.mp hle))
    exact hS ρ hζ hpos hlt

/-- **정리 7(f) 의 `⟸`, Mathlib 의 진술로.** `Tendsto dK atTop (𝓝 0)` 이면 `RiemannHypothesis` 이다. -/
theorem riemannHypothesis_of_tendsto_dK (h : Tendsto dK atTop (𝓝 0)) : RiemannHypothesis :=
  riemannHypothesis_iff_strip.mpr (strip_zeros_on_critical_line_of_tendsto_dK h)

/-- `h ∈ closure (⋃_{K ≥ 1} 𝒲_K)` 이면 `RiemannHypothesis` 이다. -/
theorem riemannHypothesis_of_mem_closure
    (h : hLp ∈ closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar))) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_dK (tendsto_dK_zero_iff.mpr h)

/-- 대우: `RiemannHypothesis` 가 거짓이면 거리열 조건도 거짓이다. -/
theorem not_tendsto_dK_of_not_riemannHypothesis (h : ¬RiemannHypothesis) :
    ¬Tendsto dK atTop (𝓝 0) :=
  fun ht => h (riemannHypothesis_of_tendsto_dK ht)

/-- 원고가 정리 7(f) 의 `⟹` 에서 인용하는 사실을 명제로 적은 것 (Báez-Duarte 정리 1.1 의 필요 방향,
제곱인수 없는 계수로, `H_*` 에서). -/
def BaezDuarteNecessity : Prop :=
  RiemannHypothesis → hLp ∈ closure (squarefreeSpan : Set Hstar)

/-- `BaezDuarteNecessity` 의 역은 증명된다: `h` 가 그 폐포에 속하면 `RiemannHypothesis` 이다. -/
theorem riemannHypothesis_of_mem_closure_squarefreeSpan
    (h : hLp ∈ closure (squarefreeSpan : Set Hstar)) : RiemannHypothesis :=
  riemannHypothesis_of_mem_closure (mem_closure_squarefree_iff.mp h)

/-- **정리 7(f), 인용한 사실을 가정으로 드러낸 꼴.** `BaezDuarteNecessity` 가 주어지면
`RiemannHypothesis ↔ Tendsto dK atTop (𝓝 0) ↔ h ∈ closure (⋃_{K ≥ 1} 𝒲_K)` 이다. -/
theorem bridge_of_baezDuarteNecessity (hBD : BaezDuarteNecessity) :
    (RiemannHypothesis ↔ Tendsto dK atTop (𝓝 0)) ∧
      (Tendsto dK atTop (𝓝 0) ↔
        hLp ∈ closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar))) :=
  ⟨⟨fun hRH => tendsto_dK_zero_iff.mpr (mem_closure_squarefree_iff.mp (hBD hRH)),
      riemannHypothesis_of_tendsto_dK⟩,
    tendsto_dK_zero_iff⟩

/-! ## 바에즈–두아르테 조건의 쌍대 꼴 -/

/-- 제곱인수 없는 모든 `a` 에서 `D_a τ̄` 에 수직인 벡터는 그 생성 공간 전체에 수직이다. -/
theorem inner_eq_zero_of_mem_squarefreeSpan {g : Hstar}
    (hg : ∀ a : ℕ, Squarefree a → inner ℂ (dilLp a) g = 0) {u : Hstar}
    (hu : u ∈ squarefreeSpan) : inner ℂ u g = 0 := by
  unfold squarefreeSpan at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact hg a ha
  | zero => exact inner_zero_left g
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- 폐포에 속한다는 것의 쌍대 꼴: `x` 가 제곱인수 없는 `D_a τ̄` 들의 생성 공간의 폐포에 속하는 것은,
그 `D_a τ̄` 들에 모두 수직인 벡터가 `x` 에도 수직인 것과 같다 (`Kᗮᗮ` 는 `K` 의 폐포이다). -/
theorem mem_closure_squarefreeSpan_iff_orthogonal (x : Hstar) :
    x ∈ closure (squarefreeSpan : Set Hstar) ↔
      ∀ g : Hstar, (∀ a : ℕ, Squarefree a → inner ℂ (dilLp a) g = 0) → inner ℂ x g = 0 := by
  have hcl : closure (squarefreeSpan : Set Hstar) =
      ((squarefreeSpanᗮᗮ : Submodule ℂ Hstar) : Set Hstar) := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, Submodule.topologicalClosure_coe]
  rw [hcl, SetLike.mem_coe, Submodule.mem_orthogonal]
  constructor
  · intro h g hg
    have hmem : g ∈ squarefreeSpanᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      exact inner_eq_zero_of_mem_squarefreeSpan hg hu
    exact inner_eq_zero_symm.mp (h g hmem)
  · intro h g hg
    rw [Submodule.mem_orthogonal] at hg
    exact inner_eq_zero_symm.mp (h g fun a ha => hg _ (Submodule.subset_span ⟨a, ha, rfl⟩))

/-- **바에즈–두아르테 조건의 쌍대 꼴.** `BaezDuarteNecessity` 는 다음과 동치이다: `RiemannHypothesis` 이면, 제곱인수
없는 모든 `a` 에서 `D_a τ̄` 에 수직인 `g ∈ H_*` 는 `h` 에도 수직이다. -/
theorem baezDuarteNecessity_iff_orthogonal :
    BaezDuarteNecessity ↔
      (RiemannHypothesis → ∀ g : Hstar,
        (∀ a : ℕ, Squarefree a → inner ℂ (dilLp a) g = 0) → inner ℂ hLp g = 0) := by
  unfold BaezDuarteNecessity
  rw [mem_closure_squarefreeSpan_iff_orthogonal]

end Gear.PD.Ch2.RH

/-! ## 쓰인 공리 -/

