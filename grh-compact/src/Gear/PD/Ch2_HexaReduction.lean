import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# 제2장: 여섯 잔차의 환원 보조정리 L1–L6

이름공간은 `Gear.PD.Ch2.HexaReduction` 이다. Mathlib 만으로 닫은 여섯 보조정리와 그 구성 정리
(모두 57 개) 를 둔다. 제2장 `Ch2_OriginFlushBridge` 의 6절이 이 정리들을 여섯 잔차 사상과 영기어 허브에 잇는다.

## L1. 역수 반사와 `d_K`

* `ν = dr|_(0,∞)`, `μ = r⁻² dr|_(0,∞)`. `measurePreserving_inv`, `measurePreserving_inv'`: `r ↦ 1/r` 이 `μ` 와 `ν`
  를 서로 옮긴다 (`lintegral_image_eq_lintegral_abs_deriv_mul`, `|(x⁻¹)'| = x⁻²`).
* `invOp : L²(ν) →ₗᵢ[ℝ] L²(μ)`, `(Π f) r = f (1/r)` (`Lp.compMeasurePreservingₗᵢ`), 역방향 `invOp'`,
  `invOp'_invOp`, `invOp_invOp'`, 위상 동형 `invHomeo`, `integral_comp_one_div`, `χ_comp_one_div`, `invOp_χL`.
* 꼬리 시험 함수 `ψ = 1_(1,∞) / x`: `inner_ψL_ρL` (`⟪ψ, ρ_a⟫ = 1/a`), `inner_ψL_χL` (`⟪ψ, χ⟫ = 0`). 연속 사영
  `proj f = f - ⟪ψ, f⟫ ρ₁` 은 `ρ_a ↦ γ_a`, `χ ↦ χ` (`proj_ρL`, `proj_χL`) 이고 `closure_span_γL` 로 폐포를 옮긴다.
* 소수곱 탑 `MK K = ∏_{j<K} p_j`, `W K = span {γ_d : d ∣ M_K}`: `W_mono`, `squarefree_dvd_MK`, `γL_mem_W`,
  `tendsto_infDist_W` (`χ ∈ closure span {ρ_a}` 이면 `d_K = infDist χ W_K → 0`), `infDist_hL`, `closure_span_iff`.
* `L1`: 위의 열 가지를 묶은 정리.

## L2. 반대칭 중점 소거와 슬롯 경계

* `L2_midpoint`: 반대칭 `A` 에서 `‖Z + ½θAZ‖² - ‖Z - ½θAZ‖² = 0`.
* `L2_slot`: `e₁ = e₁(0) + T ≥ 0`, `e₂ = e₂(0) - T ≥ 0` 이면 `-e₁(0) ≤ T ≤ e₂(0)` 이고 위로 유계가 전달된다.
* `L2`: 두 정리를 묶은 것.

## L3. 캐리 합과 변분 하한

* `L3_carry`: `M ≥ 2` 이면 `∑_{k ∈ ℤ_M} (k + 1) / M = 1`, `M ∤ 1`, `1 % M ≠ 0`.
* `normP`, `varGap`, `varGap_le`, `L3_variational`: 등거리 매장과 절단 근사에서 `Δ(D, p) = μ₀`.
* `L3`: 두 정리를 묶은 것.

## L4. 계수 일치

* `L4`: 유한차원 `ℚ`-벡터공간에서 `dim H - dim W = 0 ↔ W = ⊤`.

## L5. 제거 가능 특이점과 차수

* `L5`: `L` 이 `1` 의 구멍 뚫린 근방에서 해석적이고 `V` 가 `1` 에서 연속이며 `V(1) ≠ 0`,
  `L / ((s - 1)^r V) - c → 0` 이면 `1` 에서 해석적인 `U` 가 있어 `U(1) = c V(1)`, `s ≠ 1` 에서
  `L(s) = (s - 1)^r U(s)` 이고, `L` 이 `1` 에서 연속이면 모든 `s` 에서 그렇다.

## L6. 지시 함수 차이

* `L6`: `(∃ x, P x ≠ Q x) ↔ ∃ x, mulRight ([P x] - [Q x]) ≠ 0`.
-/

noncomputable section

namespace Gear.PD.Ch2.HexaReduction

open MeasureTheory Filter Topology Set

/-! ## L1 -/

/-- `(0, ∞)` 위의 르베그 측도. -/
def ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- `(0, ∞)` 위의 측도 `r⁻² dr`. -/
def μ : Measure ℝ := ν.withDensity fun r => ENNReal.ofReal (r ^ (-2 : ℝ))

theorem measurePreserving_inv : MeasurePreserving (fun r : ℝ => r⁻¹) μ ν := by
  refine ⟨measurable_inv, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_inv hs]
  have himg : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_Ioi.2 (inv_pos.2 (mem_Ioi.1 hx))
    · intro hy
      exact ⟨y⁻¹, mem_Ioi.2 (inv_pos.2 (mem_Ioi.1 hy)), inv_inv y⟩
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (mem_Ioi.1 hx).ne').hasDerivWithinAt)
    (fun _ _ _ _ hxy => inv_injective hxy) (s.indicator 1)
  rw [himg] at hcov
  have hpre : MeasurableSet ((fun x : ℝ => x⁻¹) ⁻¹' s) := measurable_inv hs
  calc μ ((fun x : ℝ => x⁻¹) ⁻¹' s)
      = ∫⁻ x in Ioi 0, ENNReal.ofReal |-(x ^ 2)⁻¹| * s.indicator 1 x⁻¹ := by
        rw [μ, withDensity_apply _ hpre, ← lintegral_indicator hpre, ν]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : (0 : ℝ) < x := hx
        have hrp : x ^ (-2 : ℝ) = |-(x ^ 2)⁻¹| := by
          rw [Real.rpow_neg hx0.le, Real.rpow_two, abs_neg, abs_of_pos (by positivity)]
        by_cases hxs : x⁻¹ ∈ s
        · have hx' : x ∈ (fun x : ℝ => x⁻¹) ⁻¹' s := hxs
          simp only [indicator_of_mem hx', indicator_of_mem hxs, Pi.one_apply, mul_one, hrp]
        · have hx' : x ∉ (fun x : ℝ => x⁻¹) ⁻¹' s := hxs
          simp only [indicator_of_notMem hx', indicator_of_notMem hxs, mul_zero]
    _ = ∫⁻ x in Ioi 0, s.indicator 1 x := hcov.symm
    _ = ν s := lintegral_indicator_one hs

theorem measurePreserving_inv' : MeasurePreserving (fun r : ℝ => r⁻¹) ν μ := by
  refine ⟨measurable_inv, ?_⟩
  rw [← measurePreserving_inv.map_eq, Measure.map_map measurable_inv measurable_inv]
  have hid : ((fun r : ℝ => r⁻¹) ∘ fun r : ℝ => r⁻¹) = id := funext fun r => inv_inv r
  rw [hid, Measure.map_id]

theorem one_div_fun : (fun r : ℝ => 1 / r) = fun r => r⁻¹ := funext fun r => one_div r

theorem measurePreserving_one_div : MeasurePreserving (fun r : ℝ => 1 / r) μ ν := by
  rw [one_div_fun]
  exact measurePreserving_inv

theorem measurePreserving_one_div' : MeasurePreserving (fun r : ℝ => 1 / r) ν μ := by
  rw [one_div_fun]
  exact measurePreserving_inv'

theorem measurableEmbedding_one_div : MeasurableEmbedding (fun r : ℝ => 1 / r) := by
  rw [one_div_fun]
  exact (MeasurableEquiv.inv ℝ).measurableEmbedding

/-- 역수 반사 `(Π f) r = f (1 / r)` 를 `L²(ν) → L²(μ)` 로 본 것. -/
def invOp : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ => 1 / r) measurePreserving_one_div

/-- 역수 반사의 역방향 `L²(μ) → L²(ν)`. -/
def invOp' : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ => 1 / r) measurePreserving_one_div'

theorem invOp_coeFn (f : Lp ℝ 2 ν) : invOp f =ᵐ[μ] fun r => f (1 / r) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_one_div

theorem invOp'_coeFn (g : Lp ℝ 2 μ) : invOp' g =ᵐ[ν] fun r => g (1 / r) :=
  Lp.coeFn_compMeasurePreserving g measurePreserving_one_div'

theorem invOp'_invOp (f : Lp ℝ 2 ν) : invOp' (invOp f) = f := by
  apply Lp.ext
  have h2 : (⇑(invOp f) ∘ fun r : ℝ => 1 / r) =ᵐ[ν] (fun r => f (1 / r)) ∘ fun r : ℝ => 1 / r :=
    QuasiMeasurePreserving.ae_eq_comp measurePreserving_one_div'.quasiMeasurePreserving
      (invOp_coeFn f)
  refine (invOp'_coeFn (invOp f)).trans (h2.trans (Eventually.of_forall fun r => ?_))
  simp only [Function.comp, one_div_one_div]

theorem invOp_invOp' (g : Lp ℝ 2 μ) : invOp (invOp' g) = g := by
  apply Lp.ext
  have h2 : (⇑(invOp' g) ∘ fun r : ℝ => 1 / r) =ᵐ[μ] (fun r => g (1 / r)) ∘ fun r : ℝ => 1 / r :=
    QuasiMeasurePreserving.ae_eq_comp measurePreserving_one_div.quasiMeasurePreserving
      (invOp'_coeFn g)
  refine (invOp_coeFn (invOp' g)).trans (h2.trans (Eventually.of_forall fun r => ?_))
  simp only [Function.comp, one_div_one_div]

/-- 역수 반사의 위상 동형 `L²(ν) ≃ L²(μ)`. -/
def invHomeo : Lp ℝ 2 ν ≃ₜ Lp ℝ 2 μ where
  toFun := invOp
  invFun := invOp'
  left_inv := invOp'_invOp
  right_inv := invOp_invOp'
  continuous_toFun := invOp.continuous
  continuous_invFun := invOp'.continuous

theorem integral_comp_one_div (F G : ℝ → ℝ) :
    ∫ r, F (1 / r) * G (1 / r) ∂μ = ∫ u, F u * G u ∂ν :=
  measurePreserving_one_div.integral_comp measurableEmbedding_one_div fun u => F u * G u

theorem comp_one_div_one_div (f : ℝ → ℝ) : (fun r => f (1 / (1 / r))) = f :=
  funext fun r => by rw [one_div_one_div]

/-- `χ = 1_{(0,1)}`. -/
def χ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator 1

/-- `h = 1_{(1,∞)}`. -/
def hInd : ℝ → ℝ := (Ioi (1 : ℝ)).indicator 1

theorem χ_comp_one_div : (fun r => χ (1 / r)) = hInd := by
  funext r
  simp only [χ, hInd, indicator_apply, mem_Ioo, mem_Ioi, Pi.one_apply]
  have key : (0 < 1 / r ∧ 1 / r < 1) ↔ 1 < r := by
    constructor
    · rintro ⟨h0, h1⟩
      exact (div_lt_one (one_div_pos.1 h0)).1 h1
    · intro hr
      have hr0 : 0 < r := lt_trans one_pos hr
      exact ⟨one_div_pos.2 hr0, (div_lt_one hr0).2 hr⟩
  exact if_congr key rfl rfl

theorem memLp_χ : MemLp χ 2 ν :=
  memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (1 : ℝ)
    (Or.inr ((show ν (Ioo 0 1) ≤ volume (Ioo (0 : ℝ) 1) from
      Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne)

theorem memLp_hInd : MemLp hInd 2 μ := by
  rw [← χ_comp_one_div]
  exact memLp_χ.comp_measurePreserving measurePreserving_one_div

/-- `χ` 의 `L²(ν)` 류. -/
def χL : Lp ℝ 2 ν := memLp_χ.toLp χ

/-- `h` 의 `L²(μ)` 류. -/
def hL : Lp ℝ 2 μ := memLp_hInd.toLp hInd

theorem invOp_χL : invOp χL = hL := by
  apply Lp.ext
  refine (invOp_coeFn χL).trans (EventuallyEq.trans ?_ memLp_hInd.coeFn_toLp.symm)
  have h1 := QuasiMeasurePreserving.ae_eq_comp
    measurePreserving_one_div.quasiMeasurePreserving memLp_χ.coeFn_toLp
  rw [← χ_comp_one_div]
  exact h1

/-- `ρ_a x = 1 / (a x) - ⌊1 / (a x)⌋`. -/
def ρ (a : ℕ) : ℝ → ℝ := fun x => 1 / (a * x) - ⌊1 / (a * x)⌋

theorem ρ_eq_fract (a : ℕ) (x : ℝ) : ρ a x = Int.fract (1 / (a * x)) := rfl

theorem measurable_ρ (a : ℕ) : Measurable (ρ a) :=
  measurable_fract.comp (by fun_prop : Measurable fun x : ℝ => 1 / ((a : ℝ) * x))

theorem ρ_nonneg (a : ℕ) (x : ℝ) : 0 ≤ ρ a x := Int.fract_nonneg _

theorem ρ_lt_one (a : ℕ) (x : ℝ) : ρ a x < 1 := Int.fract_lt_one _

theorem ρ_eq_of_one_lt {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 1 < x) : ρ a x = 1 / (a * x) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hax : 1 < (a : ℝ) * x := by nlinarith
  rw [ρ_eq_fract, Int.fract_eq_self]
  exact ⟨(one_div_pos.2 (by linarith)).le, (div_lt_one (by linarith)).2 hax⟩

theorem ρ_le_one_div (a : ℕ) {x : ℝ} (hx : 1 < x) : ρ a x ≤ 1 / x := by
  have hx0 : 0 < x := lt_trans one_pos hx
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [ρ, Nat.cast_zero, zero_mul, div_zero, Int.floor_zero, Int.cast_zero, sub_zero]
    exact (one_div_pos.2 hx0).le
  · rw [ρ_eq_of_one_lt ha hx]
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    exact one_div_le_one_div_of_le hx0 (by nlinarith)

/-- `L²(ν)` 판정의 지배 함수. -/
def F₀ : ℝ → ℝ := fun x =>
  (Ioc (0 : ℝ) 1).indicator 1 x + (Ioi (1 : ℝ)).indicator (fun x => x ^ (-2 : ℝ)) x

theorem integrable_F₀ : Integrable F₀ ν := by
  have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator fun x : ℝ => x ^ (-2 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
  exact (h1.add h2).integrableOn

theorem sq_le_F₀ {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hg2 : ∀ x, 1 < x → g x ≤ 1 / x) : ∀ x ∈ Ioi (0 : ℝ), ‖g x ^ 2‖ ≤ F₀ x := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx1 : x ≤ 1
  · have hF : F₀ x = 1 := by
      simp [F₀, hx0, hx1, not_lt.2 hx1]
    rw [hF]
    nlinarith [hg0 x, hg1 x]
  · replace hx1 : 1 < x := not_le.1 hx1
    have hF : F₀ x = x ^ (-2 : ℝ) := by
      simp [F₀, hx1, not_le.2 hx1]
    rw [hF, Real.rpow_neg hx0.le, Real.rpow_two]
    calc g x ^ 2 ≤ (1 / x) ^ 2 := pow_le_pow_left₀ (hg0 x) (hg2 x hx1) 2
      _ = (x ^ 2)⁻¹ := by rw [one_div, inv_pow]

theorem memLp_of_bounds {g : ℝ → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) (hg2 : ∀ x, 1 < x → g x ≤ 1 / x) : MemLp g 2 ν := by
  refine (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 ?_
  exact integrable_F₀.mono' (hgm.pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (sq_le_F₀ hg0 hg1 hg2))

theorem memLp_ρ (a : ℕ) : MemLp (ρ a) 2 ν :=
  memLp_of_bounds (measurable_ρ a) (ρ_nonneg a) (fun x => (ρ_lt_one a x).le)
    (fun _ hx => ρ_le_one_div a hx)

/-- 꼬리 시험 함수 `ψ = 1_{(1,∞)} · (1 / x)`. -/
def ψ : ℝ → ℝ := (Ioi (1 : ℝ)).indicator fun x => 1 / x

theorem ψ_bounds (x : ℝ) : 0 ≤ ψ x ∧ ψ x ≤ 1 ∧ (1 < x → ψ x ≤ 1 / x) := by
  by_cases hx : 1 < x
  · have hx0 : 0 < x := lt_trans one_pos hx
    have hψ : ψ x = 1 / x := indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx) _
    rw [hψ]
    exact ⟨(one_div_pos.2 hx0).le, (div_le_one hx0).2 hx.le, fun _ => le_rfl⟩
  · have hψ : ψ x = 0 := indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from hx) _
    rw [hψ]
    exact ⟨le_rfl, zero_le_one, fun h => absurd h hx⟩

theorem memLp_ψ : MemLp ψ 2 ν :=
  memLp_of_bounds ((by fun_prop : Measurable fun x : ℝ => 1 / x).indicator measurableSet_Ioi)
    (fun x => (ψ_bounds x).1) (fun x => (ψ_bounds x).2.1) (fun x => (ψ_bounds x).2.2)

/-- `ρ_a` 의 `L²(ν)` 류. -/
def ρL (a : ℕ) : Lp ℝ 2 ν := (memLp_ρ a).toLp (ρ a)

/-- `ψ` 의 `L²(ν)` 류. -/
def ψL : Lp ℝ 2 ν := memLp_ψ.toLp ψ

/-- `γ_d r = (1 / (d r) - ⌊1 / (d r)⌋) - (1 / r - ⌊1 / r⌋) / d`. -/
def γ (d : ℕ) : ℝ → ℝ := fun r => (1 / (d * r) - ⌊1 / (d * r)⌋) - (1 / r - ⌊1 / r⌋) / d

theorem γ_eq (d : ℕ) : γ d = ρ d - (1 / (d : ℝ)) • ρ 1 := by
  funext r
  simp only [γ, ρ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul]
  ring

theorem memLp_γ (d : ℕ) : MemLp (γ d) 2 ν := by
  rw [γ_eq]
  exact (memLp_ρ d).sub ((memLp_ρ 1).const_smul _)

/-- `γ_d` 의 `L²(ν)` 류. -/
def γL (d : ℕ) : Lp ℝ 2 ν := (memLp_γ d).toLp (γ d)

theorem γL_eq (d : ℕ) : γL d = ρL d - (1 / (d : ℝ)) • ρL 1 := by
  rw [γL, ρL, ρL, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun r => congrFun (γ_eq d) r)

theorem inner_ψL_eq {f : ℝ → ℝ} (hf : MemLp f 2 ν) :
    inner ℝ ψL (hf.toLp f) = ∫ x in Ioi (1 : ℝ), 1 / x * f x := by
  unfold ψL
  rw [L2.inner_def]
  have h1 : ∀ᵐ x ∂ν, inner ℝ (memLp_ψ.toLp ψ x) (hf.toLp f x) = ψ x * f x := by
    filter_upwards [memLp_ψ.coeFn_toLp, hf.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae h1]
  have h2 : (fun x => ψ x * f x) = (Ioi (1 : ℝ)).indicator fun x => 1 / x * f x := by
    funext x
    exact (indicator_mul_left _ _ _).symm
  rw [h2, integral_indicator measurableSet_Ioi, ν, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi zero_le_one)]

theorem inner_ψL_ρL {a : ℕ} (ha : 1 ≤ a) : inner ℝ ψL (ρL a) = 1 / a := by
  rw [ρL, inner_ψL_eq]
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : EqOn (fun x : ℝ => 1 / x * ρ a x) (fun x => 1 / (a : ℝ) * x ^ (-2 : ℝ)) (Ioi 1) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have ha0 : (0 : ℝ) < a := by linarith
    simp only
    rw [ρ_eq_of_one_lt ha hx1, Real.rpow_neg hx0.le, Real.rpow_two]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

theorem inner_ψL_χL : inner ℝ ψL χL = 0 := by
  rw [χL, inner_ψL_eq]
  have h1 : EqOn (fun x : ℝ => 1 / x * χ x) (fun _ => 0) (Ioi 1) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    simp [χ, not_lt.2 hx1.le]
  rw [setIntegral_congr_fun measurableSet_Ioi h1]
  simp

/-- 꼬리 계수를 지우는 연속 사영 `f ↦ f - ⟪ψ, f⟫ ρ₁`. -/
def proj : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ ψL).smulRight (ρL 1)

theorem proj_apply (f : Lp ℝ 2 ν) : proj f = f - inner ℝ ψL f • ρL 1 := by
  simp [proj, innerSL_apply_apply]

theorem proj_ρL {a : ℕ} (ha : 1 ≤ a) : proj (ρL a) = γL a := by
  rw [proj_apply, inner_ψL_ρL ha, γL_eq]

theorem proj_χL : proj χL = χL := by
  rw [proj_apply, inner_ψL_χL, zero_smul, sub_zero]

theorem closure_span_γL
    (hχ : χL ∈ closure (Submodule.span ℝ (ρL '' {a | Squarefree a}) : Set (Lp ℝ 2 ν))) :
    χL ∈ closure (Submodule.span ℝ (γL '' {a | Squarefree a}) : Set (Lp ℝ 2 ν)) := by
  have hle : Submodule.span ℝ (ρL '' {a | Squarefree a}) ≤
      (Submodule.span ℝ (γL '' {a | Squarefree a})).comap (proj : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (Squarefree.ne_zero ha)
    simp only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    rw [proj_ρL ha1]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  have hsub : (proj : Lp ℝ 2 ν → Lp ℝ 2 ν) ''
      (Submodule.span ℝ (ρL '' {a | Squarefree a}) : Set (Lp ℝ 2 ν)) ⊆
      Submodule.span ℝ (γL '' {a | Squarefree a}) := by
    rintro _ ⟨f, hf, rfl⟩
    exact hle hf
  have h1 := image_closure_subset_closure_image proj.continuous ⟨χL, hχ, rfl⟩
  rw [proj_χL] at h1
  exact closure_mono hsub h1

/-- 소수곱 `M_K = ∏_{j < K} p_j`. -/
def MK (K : ℕ) : ℕ := ∏ j ∈ Finset.range K, Nat.nth Nat.Prime j

theorem MK_ne_zero (K : ℕ) : MK K ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => (Nat.prime_nth_prime j).ne_zero

theorem MK_dvd {K K' : ℕ} (h : K ≤ K') : MK K ∣ MK K' :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)

theorem squarefree_dvd_MK {a : ℕ} (ha : Squarefree a) : a ∣ MK (a + 1) := by
  classical
  have hinj : Set.InjOn (Nat.nth Nat.Prime) (Finset.range (a + 1) : Set ℕ) :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
  have hMK : MK (a + 1) = ∏ p ∈ (Finset.range (a + 1)).image (Nat.nth Nat.Prime), p := by
    rw [Finset.prod_image hinj]
    rfl
  rw [hMK]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ha]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hpp, hpa, ha0⟩ := Nat.mem_primeFactors.1 hp
  rw [Finset.mem_image]
  refine ⟨Nat.count Nat.Prime p, Finset.mem_range.2 ?_, Nat.nth_count hpp⟩
  have h1 : Nat.count Nat.Prime p ≤ p := Nat.count_le Nat.Prime
  have h2 : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa
  omega

/-- `W_K = span {γ_d | d ∣ M_K}`. -/
def W (K : ℕ) : Submodule ℝ (Lp ℝ 2 ν) := Submodule.span ℝ (γL '' ((MK K).divisors : Set ℕ))

theorem W_mono : Monotone W := fun _ K' h =>
  Submodule.span_mono (image_mono (Finset.coe_subset.2
    (Nat.divisors_subset_of_dvd (MK_ne_zero K') (MK_dvd h))))

theorem γL_mem_W {a : ℕ} (ha : Squarefree a) : γL a ∈ W (a + 1) :=
  Submodule.subset_span ⟨a, Finset.mem_coe.2
    (Nat.mem_divisors.2 ⟨squarefree_dvd_MK ha, MK_ne_zero _⟩), rfl⟩

theorem tendsto_infDist_W
    (hχ : χL ∈ closure (Submodule.span ℝ (ρL '' {a | Squarefree a}) : Set (Lp ℝ 2 ν))) :
    Tendsto (fun K => Metric.infDist χL (W K : Set (Lp ℝ 2 ν))) atTop (𝓝 0) := by
  have hcl := closure_span_γL hχ
  have hle : Submodule.span ℝ (γL '' {a | Squarefree a}) ≤ ⨆ K, W K := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.mem_iSup_of_mem (a + 1) (γL_mem_W ha)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
  obtain ⟨K₀, hK₀⟩ := (Submodule.mem_iSup_of_directed W W_mono.directed_le).1 (hle hg)
  refine ⟨K₀, fun K hK => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem (W_mono hK hK₀)).trans_lt hdist

theorem infDist_hL (K : ℕ) :
    Metric.infDist hL (invOp '' (W K : Set (Lp ℝ 2 ν))) =
      Metric.infDist χL (W K : Set (Lp ℝ 2 ν)) := by
  rw [← invOp_χL]
  exact Metric.infDist_image invOp.isometry

theorem closure_span_iff (S : Set ℕ) :
    χL ∈ closure (Submodule.span ℝ (ρL '' S) : Set (Lp ℝ 2 ν)) ↔
      hL ∈ closure (Submodule.span ℝ ((fun a => invOp (ρL a)) '' S) : Set (Lp ℝ 2 μ)) := by
  have himg : (invOp : Lp ℝ 2 ν → Lp ℝ 2 μ) '' (Submodule.span ℝ (ρL '' S) : Set (Lp ℝ 2 ν)) =
      (Submodule.span ℝ ((fun a => invOp (ρL a)) '' S) : Set (Lp ℝ 2 μ)) := by
    have h := Submodule.map_coe invOp.toLinearMap (Submodule.span ℝ (ρL '' S))
    rw [Submodule.map_span, image_image] at h
    exact h.symm
  have hcl : (invOp : Lp ℝ 2 ν → Lp ℝ 2 μ) ''
      closure (Submodule.span ℝ (ρL '' S) : Set (Lp ℝ 2 ν)) =
      closure (Submodule.span ℝ ((fun a => invOp (ρL a)) '' S) : Set (Lp ℝ 2 μ)) := by
    rw [← himg]
    exact invHomeo.image_closure _
  rw [← hcl, ← invOp_χL]
  exact invOp.injective.mem_set_image.symm

theorem L1 :
    (∀ f g : Lp ℝ 2 ν, inner ℝ (invOp f) (invOp g) = inner ℝ f g ∧ ‖invOp f‖ = ‖f‖) ∧
    (∀ f : Lp ℝ 2 ν, invOp f =ᵐ[μ] fun r => f (1 / r)) ∧
    (∀ f : Lp ℝ 2 ν, invOp' (invOp f) = f) ∧ (∀ g : Lp ℝ 2 μ, invOp (invOp' g) = g) ∧
    (∀ F G : ℝ → ℝ, ∫ r, F (1 / r) * G (1 / r) ∂μ = ∫ u, F u * G u ∂ν) ∧
    (∀ f : ℝ → ℝ, (fun r => f (1 / (1 / r))) = f) ∧
    (fun r => χ (1 / r)) = hInd ∧ invOp χL = hL ∧
    (∀ S : Set ℕ, χL ∈ closure (Submodule.span ℝ (ρL '' S) : Set (Lp ℝ 2 ν)) ↔
      hL ∈ closure (Submodule.span ℝ ((fun a => invOp (ρL a)) '' S) : Set (Lp ℝ 2 μ))) ∧
    (χL ∈ closure (Submodule.span ℝ (ρL '' {a | Squarefree a}) : Set (Lp ℝ 2 ν)) →
      Tendsto (fun K => Metric.infDist χL (W K : Set (Lp ℝ 2 ν))) atTop (𝓝 0) ∧
      Tendsto (fun K => Metric.infDist hL (invOp '' (W K : Set (Lp ℝ 2 ν)))) atTop (𝓝 0)) :=
  ⟨fun f g => ⟨invOp.inner_map_map f g, invOp.norm_map f⟩, invOp_coeFn, invOp'_invOp,
    invOp_invOp', integral_comp_one_div, comp_one_div_one_div, χ_comp_one_div, invOp_χL,
    closure_span_iff, fun hχ => ⟨tendsto_infDist_W hχ, by
      simpa only [infDist_hL] using tendsto_infDist_W hχ⟩⟩

/-! ## L2 -/

theorem L2_midpoint {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : X →L[ℝ] X) (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) (Z : X) (θ : ℝ) :
    ‖Z + (1 / 2 : ℝ) • (θ • A Z)‖ ^ 2 - ‖Z - (1 / 2 : ℝ) • (θ • A Z)‖ ^ 2 = 0 := by
  have h0 : inner ℝ Z (A Z) = 0 := by
    have h := hA Z Z
    rw [real_inner_comm] at h
    linarith
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right, h0]
  ring

theorem L2_slot (e₁ e₂ T : ℝ → ℝ) (h₁ : ∀ t ≥ 0, e₁ t = e₁ 0 + T t) (h₁' : ∀ t ≥ 0, 0 ≤ e₁ t)
    (h₂ : ∀ t ≥ 0, e₂ t = e₂ 0 - T t) (h₂' : ∀ t ≥ 0, 0 ≤ e₂ t) :
    (∀ t ≥ 0, -e₁ 0 ≤ T t ∧ T t ≤ e₂ 0) ∧
      ∀ (Tc : ℝ → ℝ) (Tb : ℝ), BddAbove (Tc '' Ico 0 Tb) →
        BddAbove ((fun t => Tc t - T t) '' Ico 0 Tb) := by
  have hT : ∀ t ≥ 0, -e₁ 0 ≤ T t ∧ T t ≤ e₂ 0 := by
    intro t ht
    have a1 := h₁' t ht
    have a2 := h₂' t ht
    rw [h₁ t ht] at a1
    rw [h₂ t ht] at a2
    constructor <;> linarith
  refine ⟨hT, fun Tc Tb ⟨B, hB⟩ => ⟨B + e₁ 0, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have b1 : Tc t ≤ B := hB (mem_image_of_mem Tc ht)
  have b2 := (hT t ht.1).1
  show Tc t - T t ≤ B + e₁ 0
  linarith

theorem L2 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : X →L[ℝ] X) (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (e₁ e₂ T : ℝ → ℝ) (h₁ : ∀ t ≥ 0, e₁ t = e₁ 0 + T t) (h₁' : ∀ t ≥ 0, 0 ≤ e₁ t)
    (h₂ : ∀ t ≥ 0, e₂ t = e₂ 0 - T t) (h₂' : ∀ t ≥ 0, 0 ≤ e₂ t) :
    (∀ (Z : X) (θ : ℝ),
      ‖Z + (1 / 2 : ℝ) • (θ • A Z)‖ ^ 2 - ‖Z - (1 / 2 : ℝ) • (θ • A Z)‖ ^ 2 = 0) ∧
    (∀ t ≥ 0, -e₁ 0 ≤ T t ∧ T t ≤ e₂ 0) ∧
    ∀ (Tc : ℝ → ℝ) (Tb : ℝ), BddAbove (Tc '' Ico 0 Tb) →
      BddAbove ((fun t => Tc t - T t) '' Ico 0 Tb) :=
  ⟨L2_midpoint A hA, (L2_slot e₁ e₂ T h₁ h₁' h₂ h₂').1, (L2_slot e₁ e₂ T h₁ h₁' h₂ h₂').2⟩

/-! ## L3 -/

theorem L3_carry (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    (∑ k : ZMod M, (k.val + 1) / M) = 1 ∧ ¬M ∣ ∑ k : ZMod M, (k.val + 1) / M ∧ 1 % M ≠ 0 := by
  have hval : (-1 : ZMod M).val = M - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rw [ZMod.val_neg_one]
    omega
  have hsum : (∑ k : ZMod M, (k.val + 1) / M) = 1 := by
    rw [Finset.sum_eq_single (-1 : ZMod M)]
    · rw [hval, Nat.sub_add_cancel (by omega), Nat.div_self (by omega)]
    · intro b _ hb
      apply Nat.div_eq_of_lt
      have h1 := ZMod.val_lt b
      have h2 : b.val ≠ M - 1 := fun h => hb (ZMod.val_injective M (h.trans hval.symm))
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum, Nat.dvd_one]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact one_ne_zero

/-- 형식 노름 `‖x‖_p = √(‖x‖² + p(x)²)`. -/
def normP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Submodule ℝ E}
    (p : Seminorm ℝ D) (x : D) : ℝ :=
  Real.sqrt (‖(x : E)‖ ^ 2 + p x ^ 2)

/-- 변분 하한 `Δ(D, p) = inf {p(x)² | x ∈ D, ‖x‖ = 1}`. -/
def varGap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Submodule ℝ E)
    (p : Seminorm ℝ D) : ℝ :=
  sInf {t | ∃ x : D, ‖(x : E)‖ = 1 ∧ p x ^ 2 = t}

theorem varGap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Submodule ℝ E}
    (p : Seminorm ℝ D) (y : D) : varGap D p * ‖(y : E)‖ ^ 2 ≤ p y ^ 2 := by
  rcases (norm_nonneg (y : E)).eq_or_lt with hy | hy
  · rw [← hy, zero_pow two_ne_zero, mul_zero]
    exact sq_nonneg _
  · have hbdd : BddBelow {t | ∃ x : D, ‖(x : E)‖ = 1 ∧ p x ^ 2 = t} :=
      ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩
    have hmem : p (‖(y : E)‖⁻¹ • y) ^ 2 ∈ {t | ∃ x : D, ‖(x : E)‖ = 1 ∧ p x ^ 2 = t} := by
      refine ⟨‖(y : E)‖⁻¹ • y, ?_, rfl⟩
      rw [Submodule.coe_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy),
        inv_mul_cancel₀ hy.ne']
    have h1 : varGap D p ≤ (‖(y : E)‖⁻¹ * p y) ^ 2 := by
      have h := csInf_le hbdd hmem
      rwa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy)] at h
    have hy' : ‖(y : E)‖ ≠ 0 := hy.ne'
    calc varGap D p * ‖(y : E)‖ ^ 2 ≤ (‖(y : E)‖⁻¹ * p y) ^ 2 * ‖(y : E)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = p y ^ 2 := by field_simp

theorem L3_variational {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Submodule ℝ E}
    (p : Seminorm ℝ D) {ι : Type*} (l : Filter ι) [l.NeBot]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Dᵢ : ∀ i, Submodule ℝ (F i)) (pᵢ : ∀ i, Seminorm ℝ (Dᵢ i))
    (J : ∀ i, F i →ₗᵢ[ℝ] E) (hJ : ∀ i (y : Dᵢ i), J i y ∈ D) (P : ∀ i, D → Dᵢ i)
    (hp : ∀ i (y : Dᵢ i), p ⟨J i y, hJ i y⟩ = pᵢ i y)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hgap : ∀ i, varGap (Dᵢ i) (pᵢ i) = μ₀)
    (happrox : ∀ x : D, Tendsto (fun i => normP p (x - ⟨J i (P i x), hJ i (P i x)⟩)) l (𝓝 0)) :
    varGap D p = μ₀ := by
  have hne : ∀ i, {t | ∃ y : Dᵢ i, ‖(y : F i)‖ = 1 ∧ pᵢ i y ^ 2 = t}.Nonempty := by
    intro i
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have h := hgap i
    rw [varGap, hcon, Real.sInf_empty] at h
    linarith
  have hlow : ∀ t ∈ {t | ∃ x : D, ‖(x : E)‖ = 1 ∧ p x ^ 2 = t}, μ₀ ≤ t := by
    rintro _ ⟨x, hx1, rfl⟩
    let a : ι → D := fun i => ⟨J i (P i x), hJ i (P i x)⟩
    have hb1 : ∀ i, ‖((x - a i : D) : E)‖ ≤ normP p (x - a i) := fun i =>
      calc ‖((x - a i : D) : E)‖ = Real.sqrt (‖((x - a i : D) : E)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖((x - a i : D) : E)‖ ^ 2 + p (x - a i) ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        _ = normP p (x - a i) := rfl
    have hb2 : ∀ i, p (x - a i) ≤ normP p (x - a i) := fun i =>
      calc p (x - a i) = Real.sqrt (p (x - a i) ^ 2) := (Real.sqrt_sq (apply_nonneg p _)).symm
        _ ≤ Real.sqrt (‖((x - a i : D) : E)‖ ^ 2 + p (x - a i) ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        _ = normP p (x - a i) := rfl
    have hT1 : Tendsto (fun i => ‖((a i : D) : E)‖) l (𝓝 ‖(x : E)‖) := by
      have h : Tendsto (fun i => ((a i : D) : E)) l (𝓝 (x : E)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) (happrox x)
        rw [norm_sub_rev, ← Submodule.coe_sub]
        exact hb1 i
      exact h.norm
    have hT2 : Tendsto (fun i => p (a i)) l (𝓝 (p x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) (happrox x)
      rw [Real.norm_eq_abs]
      calc |p (a i) - p x| ≤ p (a i - x) := abs_sub_map_le_sub p _ _
        _ = p (x - a i) := map_sub_rev p _ _
        _ ≤ normP p (x - a i) := hb2 i
    have hstep : ∀ i, μ₀ * ‖((a i : D) : E)‖ ^ 2 ≤ p (a i) ^ 2 := by
      intro i
      have h1 := varGap_le (pᵢ i) (P i x)
      rw [hgap i] at h1
      have h2 : ‖((a i : D) : E)‖ = ‖((P i x : Dᵢ i) : F i)‖ := (J i).norm_map _
      rw [h2, show p (a i) = pᵢ i (P i x) from hp i (P i x)]
      exact h1
    have hlim := le_of_tendsto_of_tendsto' ((hT1.pow 2).const_mul μ₀) (hT2.pow 2) hstep
    rw [hx1] at hlim
    simpa using hlim
  have hup : ∀ w, μ₀ < w → ∃ t ∈ {t | ∃ x : D, ‖(x : E)‖ = 1 ∧ p x ^ 2 = t}, t < w := by
    intro w hw
    obtain ⟨i₀⟩ := Filter.nonempty_of_neBot l
    have hlt : sInf {t | ∃ y : Dᵢ i₀, ‖(y : F i₀)‖ = 1 ∧ pᵢ i₀ y ^ 2 = t} < w := by
      have h := hgap i₀
      rw [varGap] at h
      rw [h]
      exact hw
    obtain ⟨_, ⟨y, hy1, rfl⟩, hyw⟩ := exists_lt_of_csInf_lt (hne i₀) hlt
    refine ⟨pᵢ i₀ y ^ 2, ⟨⟨J i₀ y, hJ i₀ y⟩, ?_, ?_⟩, hyw⟩
    · show ‖J i₀ (y : F i₀)‖ = 1
      rw [(J i₀).norm_map, hy1]
    · rw [hp]
  have hSne : {t | ∃ x : D, ‖(x : E)‖ = 1 ∧ p x ^ 2 = t}.Nonempty := by
    obtain ⟨t, ht, -⟩ := hup (μ₀ + 1) (by linarith)
    exact ⟨t, ht⟩
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt hSne hlow hup

theorem L3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Submodule ℝ E}
    (p : Seminorm ℝ D) {ι : Type*} (l : Filter ι) [l.NeBot]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Dᵢ : ∀ i, Submodule ℝ (F i)) (pᵢ : ∀ i, Seminorm ℝ (Dᵢ i))
    (J : ∀ i, F i →ₗᵢ[ℝ] E) (hJ : ∀ i (y : Dᵢ i), J i y ∈ D) (P : ∀ i, D → Dᵢ i)
    (hp : ∀ i (y : Dᵢ i), p ⟨J i y, hJ i y⟩ = pᵢ i y)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hgap : ∀ i, varGap (Dᵢ i) (pᵢ i) = μ₀)
    (happrox : ∀ x : D, Tendsto (fun i => normP p (x - ⟨J i (P i x), hJ i (P i x)⟩)) l (𝓝 0)) :
    (∀ (M : ℕ) [NeZero M], 2 ≤ M →
      (∑ k : ZMod M, (k.val + 1) / M) = 1 ∧ ¬M ∣ ∑ k : ZMod M, (k.val + 1) / M ∧ 1 % M ≠ 0) ∧
    varGap D p = μ₀ :=
  ⟨fun M _ hM => L3_carry M hM, L3_variational p l Dᵢ pᵢ J hJ P hp hμ₀ hgap happrox⟩

/-! ## L4 -/

theorem L4 {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (W : Submodule ℚ H) : Module.finrank ℚ H - Module.finrank ℚ W = 0 ↔ W = ⊤ := by
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le W
    omega
  · rintro rfl
    simp

/-! ## L5 -/

theorem L5 {L V : ℂ → ℂ} {c : ℂ} {r : ℕ} (hL : ∀ᶠ s in 𝓝[≠] (1 : ℂ), AnalyticAt ℂ L s)
    (hV : ContinuousAt V 1) (hV1 : V 1 ≠ 0)
    (hlim : Tendsto (fun s => L s / ((s - 1) ^ r * V s) - c) (𝓝[≠] 1) (𝓝 0)) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧ U 1 = c * V 1 ∧
      (∀ s, s ≠ 1 → L s = (s - 1) ^ r * U s) ∧
      (ContinuousAt L 1 → ∀ s, L s = (s - 1) ^ r * U s) := by
  classical
  let U : ℂ → ℂ := fun s => if s = 1 then c * V 1 else L s / (s - 1) ^ r
  have hne : ∀ s : ℂ, s ≠ 1 → (s - 1) ^ r ≠ 0 := fun s hs => pow_ne_zero _ (sub_ne_zero.2 hs)
  have hUeq : ∀ s : ℂ, s ≠ 1 → U s = L s / (s - 1) ^ r := fun s hs => ite_eq_right hs
  have hU1 : U 1 = c * V 1 := ite_eq_left rfl
  have hfac : ∀ s : ℂ, s ≠ 1 → L s = (s - 1) ^ r * U s := fun s hs => by
    rw [hUeq s hs, mul_div_cancel₀ _ (hne s hs)]
  have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ U z := by
    filter_upwards [hL, self_mem_nhdsWithin] with z hz hz1
    have hz1' : z ≠ 1 := hz1
    have heq : U =ᶠ[𝓝 z] fun s => L s / (s - 1) ^ r := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz1'] with s hs
      exact hUeq s hs
    have hpow : DifferentiableAt ℂ (fun s : ℂ => (s - 1) ^ r) z := by fun_prop
    exact (hz.differentiableAt.div hpow (hne z hz1')).congr_of_eventuallyEq heq
  have hVne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), V s ≠ 0 := nhdsWithin_le_nhds (hV.eventually_ne hV1)
  have hlim' : Tendsto (fun s => L s / ((s - 1) ^ r * V s)) (𝓝[≠] 1) (𝓝 c) := by
    simpa using hlim.add_const c
  have hUlim : Tendsto U (𝓝[≠] 1) (𝓝 (c * V 1)) := by
    have h2 : Tendsto (fun s => L s / ((s - 1) ^ r * V s) * V s) (𝓝[≠] 1) (𝓝 (c * V 1)) :=
      hlim'.mul (hV.tendsto.mono_left nhdsWithin_le_nhds)
    refine h2.congr' ?_
    filter_upwards [hVne, self_mem_nhdsWithin] with s hs hs1
    rw [hUeq s hs1, ← div_div, div_mul_cancel₀ _ hs]
  have hcont : ContinuousAt U 1 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hU1]
    exact hUlim
  refine ⟨U, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hcont,
    hU1, hfac, fun hLc s => ?_⟩
  by_cases hs : s = 1
  · subst hs
    have hA : Tendsto L (𝓝[≠] 1) (𝓝 (L 1)) := hLc.tendsto.mono_left nhdsWithin_le_nhds
    have hB : Tendsto (fun s => (s - 1) ^ r * U s) (𝓝[≠] 1) (𝓝 ((1 - 1) ^ r * U 1)) :=
      (((continuousAt_id.sub continuousAt_const).pow r).mul hcont).tendsto.mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique_of_eventuallyEq hA hB
      (by filter_upwards [self_mem_nhdsWithin] with s hs using hfac s hs)
  · exact hfac s hs

/-! ## L6 -/

theorem L6 {α : Type*} (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (∃ x, P x ≠ Q x) ↔
      ∃ x, AddMonoidHom.mulRight ((if P x then (1 : ℤ) else 0) - if Q x then 1 else 0) ≠ 0 := by
  have hm : ∀ r : ℤ, AddMonoidHom.mulRight r ≠ 0 ↔ r ≠ 0 := by
    intro r
    constructor
    · rintro h rfl
      apply h
      ext
      simp
    · intro hr h
      apply hr
      simpa using congrArg (fun f : ℤ →+ ℤ => f 1) h
  refine exists_congr fun x => ?_
  rw [hm]
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

end Gear.PD.Ch2.HexaReduction
