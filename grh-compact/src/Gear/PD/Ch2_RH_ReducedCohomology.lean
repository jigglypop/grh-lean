-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch2_RH

/-!
# 제곱인수 없는 약수 잔차 복합체의 축약 코호몰로지

`Ch2_RH_Space` 의 `H_* = L²((0, ∞), dr / r²)`, `h = 𝟙(r > 1)`, 약수 잔차 `γ_d` 위에서 다음을 증명한다.
이름공간은 `Gear.PD.Ch2.RH.Reduced` 이다.

* 0-사슬 `ℕ →₀ ℂ` 에서 `H_*` 로 가는 경계 사상 `boundary c = ∑_d c_d γ_d` (제곱인수 없는 `d` 만).
  상은 `⨆ K, 𝒲_K` 이다 (`range_boundary`).
* 축약 1차 코호몰로지 `ReducedH1 = H_* ⧸ closedImage` (`closedImage` 는 경계 상의 닫힘) 와 `h` 의
  류 `cls`.
* `cls_eq_zero_iff_tendsto_dK`: `cls = 0 ↔ Tendsto dK atTop (𝓝 0)`.
* `cls_eq_zero_iff_orthogonal`: `cls = 0 ↔` 「제곱인수 없는 모든 `d` 에서 `γ_d` 에 수직인 `g` 는 `h` 에도
  수직이다」.
* `riemannHypothesis_of_cls_eq_zero`: `cls = 0 → RiemannHypothesis`.
* `cls_ne_zero_of_zero`: `ζ(ρ) = 0`, `1/2 < Re ρ < 1` 이면 `cls ≠ 0`. 증인은 `Ch2_RH_Bridge` 의 시험 함수
  `probeLp` 이다 (모든 `γ_d` 에 수직이고 `⟪probe, h⟫ = 1/ρ`).
* `baezDuarteNecessity_iff_cls`: `Ch2_RH` 의 `BaezDuarteNecessity` 는 `RiemannHypothesis → cls = 0` 과
  같다. `riemannHypothesis_iff_cls_eq_zero_of_baezDuarte`: 그것이 주어지면 `RiemannHypothesis ↔ cls = 0`.
-/

section

namespace Gear.PD.Ch2.RH.Reduced

open Gear.PD.Ch2.RH Set Filter Topology

/-! ## 경계 사상과 축약 코호몰로지 -/

/-- 제곱인수 없는 `d` 에서 `γ_d`, 아니면 `0`. -/
noncomputable def gammaFam (d : ℕ) : Hstar := if Squarefree d then gammaLp d else 0

/-- 경계 사상 `ℕ →₀ ℂ → H_*`, `c ↦ ∑_d c_d γ_d` (제곱인수 없는 `d` 만). -/
noncomputable def boundary : (ℕ →₀ ℂ) →ₗ[ℂ] Hstar := Finsupp.linearCombination ℂ gammaFam

/-- 경계 상의 닫힘. -/
noncomputable def closedImage : Submodule ℂ Hstar :=
  (LinearMap.range boundary).topologicalClosure

/-- 축약 1차 코호몰로지: `H_*` 를 경계 상의 닫힘으로 나눈 몫. -/
abbrev ReducedH1 : Type := Hstar ⧸ closedImage

/-- `h` 의 축약 코호몰로지 류. -/
noncomputable def cls : ReducedH1 := closedImage.mkQ hLp

theorem gammaFam_mem_iSup_W (d : ℕ) : gammaFam d ∈ (⨆ K, W K) := by
  unfold gammaFam
  split_ifs with hd
  · exact gammaLp_mem_iSup_W hd
  · exact Submodule.zero_mem _

/-- 경계 사상의 상은 `⨆ K, 𝒲_K` 이다. -/
theorem range_boundary : LinearMap.range boundary = ⨆ K, W K := by
  rw [boundary, Finsupp.range_linearCombination]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact gammaFam_mem_iSup_W d
  · refine iSup_le fun K => Submodule.span_le.mpr ?_
    rintro _ ⟨d, hd, rfl⟩
    have hd' := Nat.mem_divisors.mp (Finset.mem_coe.mp hd)
    have hsq : Squarefree d := (squarefree_primorialFirst K).squarefree_of_dvd hd'.1
    refine Submodule.subset_span ⟨d, ?_⟩
    simp [gammaFam, hsq]

theorem coe_closedImage :
    (closedImage : Set Hstar) = closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar)) := by
  rw [closedImage, Submodule.topologicalClosure_coe, range_boundary, coe_iSup_W, iUnion_W_eq]

/-! ## 류의 소멸과 거리열, 직교 판정, 리만 가설 -/

theorem cls_eq_zero_iff_mem_closure :
    cls = 0 ↔ hLp ∈ closure (⋃ K ∈ Ici (1 : ℕ), (W K : Set Hstar)) := by
  rw [cls, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← SetLike.mem_coe, coe_closedImage]

/-- **류의 소멸과 거리열.** `cls = 0 ↔ Tendsto dK atTop (𝓝 0)`. -/
theorem cls_eq_zero_iff_tendsto_dK : cls = 0 ↔ Tendsto dK atTop (𝓝 0) := by
  rw [cls_eq_zero_iff_mem_closure, tendsto_dK_zero_iff]

theorem mem_orthogonal_range_boundary_iff (g : Hstar) :
    g ∈ (LinearMap.range boundary)ᗮ ↔ ∀ d : ℕ, Squarefree d → inner ℂ (gammaLp d) g = 0 := by
  rw [boundary, Finsupp.range_linearCombination, Submodule.mem_orthogonal]
  constructor
  · intro h d hd
    have h' := h (gammaFam d) (Submodule.subset_span ⟨d, rfl⟩)
    simpa [gammaFam, hd] using h'
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, rfl⟩ := hx
      unfold gammaFam
      split_ifs with hd
      · exact h d hd
      · exact inner_zero_left _
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **류의 소멸의 직교 꼴.** `cls = 0` 은 「제곱인수 없는 모든 `d` 에서 `γ_d` 에 수직인 `g` 는 `h` 에도
수직이다」 와 같다. -/
theorem cls_eq_zero_iff_orthogonal :
    cls = 0 ↔ ∀ g : Hstar, (∀ d : ℕ, Squarefree d → inner ℂ (gammaLp d) g = 0) →
      inner ℂ hLp g = 0 := by
  have hcl : closedImage = (LinearMap.range boundary)ᗮᗮ := by
    rw [closedImage, Submodule.orthogonal_orthogonal_eq_closure]
  rw [cls, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hcl, Submodule.mem_orthogonal]
  constructor
  · intro h g hg
    exact inner_eq_zero_symm.mp (h g ((mem_orthogonal_range_boundary_iff g).mpr hg))
  · intro h g hg
    exact inner_eq_zero_symm.mp (h g ((mem_orthogonal_range_boundary_iff g).mp hg))

/-- **류의 소멸에서 리만 가설로.** -/
theorem riemannHypothesis_of_cls_eq_zero (h : cls = 0) : RiemannHypothesis :=
  riemannHypothesis_of_tendsto_dK (cls_eq_zero_iff_tendsto_dK.mp h)

/-- **반례의 대응.** `ζ(ρ) = 0`, `1/2 < Re ρ < 1` 이면 `cls ≠ 0`. 증인은 시험 함수 `probeLp` 이다. -/
theorem cls_ne_zero_of_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) : cls ≠ 0 := by
  intro h
  have h0 := cls_eq_zero_iff_orthogonal.mp h (probeLp hρ)
    (fun d _ => inner_eq_zero_symm.mp (inner_probeLp_gammaLp hζ hρ h1 d))
  have h2 : inner ℂ (probeLp hρ) hLp = 0 := inner_eq_zero_symm.mp h0
  rw [inner_probeLp_hLp hρ] at h2
  have hρ0 : ρ ≠ 0 := by
    intro h'
    rw [h'] at hρ
    norm_num at hρ
  exact one_div_ne_zero hρ0 h2

/-! ## 바에즈–두아르테 조건과의 동치 -/

/-- `Ch2_RH` 의 `BaezDuarteNecessity` 는 `RiemannHypothesis → cls = 0` 과 같다. -/
theorem baezDuarteNecessity_iff_cls : BaezDuarteNecessity ↔ (RiemannHypothesis → cls = 0) := by
  unfold BaezDuarteNecessity
  rw [cls_eq_zero_iff_mem_closure, mem_closure_squarefree_iff]

/-- `BaezDuarteNecessity` 가 주어지면 `RiemannHypothesis ↔ cls = 0`. -/
theorem riemannHypothesis_iff_cls_eq_zero_of_baezDuarte (hBD : BaezDuarteNecessity) :
    RiemannHypothesis ↔ cls = 0 :=
  ⟨baezDuarteNecessity_iff_cls.mp hBD, riemannHypothesis_of_cls_eq_zero⟩

end Gear.PD.Ch2.RH.Reduced

/-! ## 쓰인 공리 -/

