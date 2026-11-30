import Gear.PD.OriginGearHub
import Gear.PD.Ch2_RH_SeamResidue
import Gear.PD.Ch2_HexaReduction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Zero-Gear Hub 6-Way Residual Bridge & Concrete Gear Model (Lean 4.35 Port)

Ported from PrincipiaDiscreta.Ch2.OriginFlushBridge (§§2, 3, 6, 8).
Connects all 6 residual homomorphisms (
emHom₁–
emHom₆) through the zero-gear hub
X₀ = ZMod 1 (Gear.PD.OriginGearHub), links HexaReduction (L1–L6) to the RH seam
residue (h1_tfae), and constructs the complete 6-slot concrete gear model
(gear_model_hexa_of_zeroGearSeam, gear_model_hexa_iff_zeroGearSeam).

Zero custom axioms; zero sorry.
-/

namespace Gear.PD.HexaBridge

open Filter Topology
open Gear.PD.OriginGearHub

/-! ## 2. 여섯 잔차와 잔차 사상 -/

section Residues

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
variable {H : Type*} [AddCommGroup H] [Module ℚ H] {β κ α : Type*}

/-- **무시할 수 있는 잔차.** 필터 `l` 을 따라 `0` 으로 가는 함수의 부분군. -/
def nullSubgroup {X : Type*} (V : Type*) [AddCommGroup V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousNeg V] (l : Filter X) : AddSubgroup (X → V) where
  carrier := {f | Tendsto f l (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    have h := hf.add hg
    rw [add_zero] at h
    exact h
  neg_mem' := by
    intro f hf
    have h := hf.neg
    rw [neg_zero] at h
    exact h

/-- **창 유계.** 존재 창 `[0, min(T, T*))` 마다 유계인 함수의 부분군. -/
def windowBounded (Tstar : WithTop ℝ) : AddSubgroup (ℝ → ℝ) where
  carrier := {f | ∀ T : ℝ, ∃ C, ∀ t, 0 ≤ t → t < T → (t : WithTop ℝ) < Tstar → |f t| ≤ C}
  zero_mem' := by
    intro T
    exact ⟨0, fun t _ _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg T
    obtain ⟨C₁, h₁⟩ := hf T
    obtain ⟨C₂, h₂⟩ := hg T
    exact ⟨C₁ + C₂, fun t h0 hT hs =>
      (abs_add_le (f t) (g t)).trans (add_le_add (h₁ t h0 hT hs) (h₂ t h0 hT hs))⟩
  neg_mem' := by
    intro f hf T
    obtain ⟨C, h⟩ := hf T
    exact ⟨C, fun t h0 hT hs => by simpa using h t h0 hT hs⟩

/-- **이격 전달 잔차** `Rem₂(t) = 𝒯ᶜ(t) - 𝒯(t)`. -/
def Rem₂ (transfer gear : ℝ → ℝ) : ℝ → ℝ := transfer - gear

/-- **변분 간극** `Δ(D, p) = inf {p(x)² : x ∈ D, ‖x‖ = 1}` (단위 벡터가 없으면 `⊤`). -/
noncomputable def variationalGap (D : Submodule 𝕜 E) (p : Seminorm 𝕜 D) : EReal :=
  ⨅ x : {x : D // ‖(x : E)‖ = 1}, ((p x.1 ^ 2 : ℝ) : EReal)

/-- **절단 잔차** `Rem₃(x, i) = ‖x - J_i P_i x‖_p`, 형식 노름 `‖z‖_p = √(‖z‖² + p(z)²)`. -/
noncomputable def Rem₃ (D : Submodule 𝕜 E) (p : Seminorm 𝕜 D) (Dl : ∀ i, Submodule 𝕜 (F i))
    (J : ∀ i, F i →ₗᵢ[𝕜] E) (hmap : ∀ i (y : Dl i), J i (y : F i) ∈ D) (P : ∀ i, D → Dl i)
    (x : D) (i : ι) : ℝ :=
  Real.sqrt (‖(x : E) - J i (P i x : F i)‖ ^ 2 + p (x - ⟨J i (P i x : F i), hmap i (P i x)⟩) ^ 2)

/-- **감김수 행렬** `𝖶 = (w_i(z_α))`. -/
def windingMatrix (w : H →ₗ[ℚ] β → ℚ) (z : κ → H) : Matrix β κ ℚ := Matrix.of fun i a => w (z a) i

/-- **감김수 계수 결손** `Rem₄ = dim_ℚ H - rank_ℚ 𝖶`. -/
noncomputable def Rem₄ [Fintype κ] (w : H →ₗ[ℚ] β → ℚ) (z : κ → H) : ℕ :=
  Module.finrank ℚ H - (windingMatrix w z).rank

/-- **약분 잔차** `Rem₅(s) = L(s) / ((s - 1)^r V(s)) - c`. -/
noncomputable def Rem₅ (L V : ℂ → ℂ) (r : ℕ) (c s : ℂ) : ℂ := L s / ((s - 1) ^ r * V s) - c

/-- **판정 오차 잔차** `Rem₆(S, M)`: 판정기 `M` 의 답이 언어 `S` 와 다른 입력의 집합. -/
def Rem₆ (S : Set α) (M : α → Bool) : Set α := {x | ¬(M x = true ↔ x ∈ S)}

/-- `𝐏 = {S : ∃ M ∈ 𝔐, Rem₆(S, M) = ∅}`: 판정기의 모임 `𝔐` 이 틀리지 않고 판정하는 언어 전체. -/
def polyClass (dec : Set (α → Bool)) : Set (Set α) := {S | ∃ M ∈ dec, Rem₆ S M = ∅}

/-- **판정 오차의 지시 함수**: 오차 입력에서 `1`, 나머지에서 `0`. -/
noncomputable def errorIndicator (S : Set α) (M : α → Bool) : α → ℤ := (Rem₆ S M).indicator 1

/-- 판정 오차의 지시 함수가 `0` 인 것은 판정 오차가 없는 것과 같다. -/
theorem errorIndicator_eq_zero_iff (S : Set α) (M : α → Bool) :
    errorIndicator S M = 0 ↔ Rem₆ S M = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    have hx' := congr_fun h x
    rw [errorIndicator, Set.indicator_of_mem hx] at hx'
    simp at hx'
  · intro h
    funext x
    simp [errorIndicator, Set.indicator_of_notMem (h x)]

open Gear.PD.Ch2.RH.SeamResidue in
/-- **이음매 잔차 사상** (리만 가설): `x ↦ w(x) • r_h`. -/
noncomputable def remHom₁ := residueHom seamResidueH

/-- **이격 전달 잔차 사상** (나비에–스토크스): `Rem₂` 를 창 유계 함수를 무시한 몫군에 싣는다. -/
noncomputable def remHom₂ (Tstar : WithTop ℝ) (transfer gear : ℝ → ℝ) :
    Omega 1 →+ (ℝ → ℝ) ⧸ windowBounded Tstar :=
  residueHom (QuotientAddGroup.mk (s := windowBounded Tstar) (Rem₂ transfer gear))

/-- **절단 잔차 사상** (양–밀스): `Rem₃` 를 필터 `l` 을 따라 `0` 으로 가는 함수를 무시한 몫군에 싣는다. -/
noncomputable def remHom₃ (D : Submodule 𝕜 E) (p : Seminorm 𝕜 D) (Dl : ∀ i, Submodule 𝕜 (F i))
    (J : ∀ i, F i →ₗᵢ[𝕜] E) (hmap : ∀ i (y : Dl i), J i (y : F i) ∈ D) (P : ∀ i, D → Dl i)
    (l : Filter ι) : Omega 1 →+ (ι → D → ℝ) ⧸ nullSubgroup (D → ℝ) l :=
  residueHom (QuotientAddGroup.mk (s := nullSubgroup (D → ℝ) l) fun i x => Rem₃ D p Dl J hmap P x i)

/-- **감김수 계수 결손 사상** (호지). -/
noncomputable def remHom₄ [Fintype κ] (w : H →ₗ[ℚ] β → ℚ) (z : κ → H) : Omega 1 →+ ℤ :=
  residueHom (Rem₄ w z : ℤ)

/-- **약분 잔차 사상** (버치–스위너턴다이어): `Rem₅` 를 `s → 1` 에서 `0` 으로 가는 함수를 무시한 몫군에
싣는다. -/
noncomputable def remHom₅ (L V : ℂ → ℂ) (r : ℕ) (c : ℂ) :
    Omega 1 →+ (ℂ → ℂ) ⧸ nullSubgroup ℂ (𝓝[≠] (1 : ℂ)) :=
  residueHom (QuotientAddGroup.mk (s := nullSubgroup ℂ (𝓝[≠] (1 : ℂ))) (Rem₅ L V r c))

/-- **판정 오차 사상** (P 대 NP): 판정 오차의 지시 함수를 싣는다. -/
noncomputable def remHom₆ (S : Set α) (M : α → Bool) : Omega 1 →+ (α → ℤ) :=
  residueHom (errorIndicator S M)

/-- **잔차계.** 다섯 잔차의 자료 `(T*, Y, 𝒯ᶜ, e, 𝒯; D, p, D_i, p_i, J_i, μ₀; w; L, V, c; 𝔐, 𝐍𝐏, ≼, R)` 와
조건 (R2)–(R6). -/
structure RemainderSystem (Tstar : WithTop ℝ) (ens transfer slot gear : ℝ → ℝ)
    (D : Submodule 𝕜 E) (p : Seminorm 𝕜 D) (Dl : ∀ i, Submodule 𝕜 (F i))
    (pl : ∀ i, Seminorm 𝕜 (Dl i)) (J : ∀ i, F i →ₗᵢ[𝕜] E) (μ₀ : ℝ) (w : H →ₗ[ℚ] β → ℚ)
    (L V : ℂ → ℂ) (c : ℂ) (dec : Set (α → Bool)) (NP : Set (Set α)) (red : Set α → Set α → Prop)
    (R : Set α) : Prop where
  /-- (R2a) `0 ≤ t < T*` 에서 `Y(t) ≤ Y(0) + 2 𝒯ᶜ(t)`. -/
  enstrophy : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tstar → ens t ≤ ens 0 + 2 * transfer t
  /-- (R2b) `T* = τ < ∞` 이면 `Y` 는 `[0, τ)` 에서 위로 유계가 아니다. -/
  continuation : ∀ τ : ℝ, Tstar = (τ : WithTop ℝ) → ¬BddAbove (ens '' Set.Ico 0 τ)
  /-- (R2c) 전달량을 내주는 슬롯: `t ≥ 0` 에서 `e(t) ≥ 0` 이고 `e(t) = e(0) - 𝒯(t)`. -/
  slotBalance : ∀ t, 0 ≤ t → 0 ≤ slot t ∧ slot t = slot 0 - gear t
  /-- (R3a) `J_i (D_i) ⊆ D`. -/
  embed : ∀ i (y : Dl i), J i (y : F i) ∈ D
  /-- (R3b) `p(J_i y) = p_i(y)`. -/
  energy : ∀ i (y : Dl i), p ⟨J i (y : F i), embed i y⟩ = pl i y
  /-- (R3c) 모든 층의 변분 간극은 `μ₀` 이다. -/
  layerGap : ∀ i, variationalGap (Dl i) (pl i) = (μ₀ : EReal)
  /-- (R4) 감김수 좌표 `w` 는 단사이다. -/
  winding : Function.Injective w
  /-- (R5) `L`, `V` 는 `1` 에서 해석적이고 `c ≠ 0`, `V(1) ≠ 0`. -/
  analytic : AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ V 1 ∧ c ≠ 0 ∧ V 1 ≠ 0
  /-- (R6) `𝐏 ⊆ 𝐍𝐏`, `𝐏` 는 환원에 대해 아래로 닫혀 있고, `R ∈ 𝐍𝐏` 이며 `𝐍𝐏` 의 모든 언어가 `R` 로 환원된다. -/
  complete : polyClass dec ⊆ NP ∧ (∀ S₁ S₂, red S₁ S₂ → S₂ ∈ polyClass dec → S₁ ∈ polyClass dec) ∧
    R ∈ NP ∧ ∀ S ∈ NP, red S R

/-! ## 3. 허브 소거의 통합 -/

open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.Reduced Gear.PD.Ch2.RH.BaezDuarte
  Gear.PD.Ch2.RH.SeamResidue in
/-- **영기어 허브 5중 동치.** 이음매 잔차 사상이 `X₀` 를 경유한다 `↔ r_h = 0 ↔ [h] = 0 ↔ Σ = id_{G₀} ↔
d_K → 0`. -/
theorem fivefold_zero_gear_hub_iff :
    List.TFAE [ThroughZeroGear remHom₁, seamResidueH = 0, cls = 0, CriticalLineZetaApprox,
      Tendsto dK atTop (𝓝 0)] := by
  tfae_have 1 ↔ 2 := residueHom_through_iff _
  tfae_have 2 ↔ 3 := seamResidueH_eq_zero_iff_cls
  tfae_have 2 ↔ 4 := seamResidueH_eq_zero_iff_criticalLineZetaApprox
  tfae_have 2 ↔ 5 := seamResidueH_eq_zero_iff_tendsto_dK
  tfae_finish

open Gear.PD.Ch2.RH.SeamResidue in
/-- **영기어 허브를 지나는 여섯 잔차의 소거.** 잔차계에서 다음이 한꺼번에 성립한다.

1. `RH ↔ remHom₁` 이 `X₀` 를 경유한다.
2. `remHom₂` 가 `X₀` 를 경유하면 `T* = ∞`.
3. `remHom₃` 이 `X₀` 를 경유하면 `Δ(D, p) = μ₀`.
4. `remHom₄` 가 `X₀` 를 경유한다 `↔ C = H`.
5. `remHom₅` 가 `X₀` 를 경유한다 `↔ ord_{s=1} L = r ∧ L = (s - 1)^r U, U(1) = c V(1)`.
6. `remHom₆ R M` 이 `X₀` 를 경유하지 않는다 `↔ Rem₆ R M ≠ ∅`, 그리고 `𝐏 ≠ 𝐍𝐏 ↔` 모든 `M ∈ 𝔐` 에서 `remHom₆ R M`
   이 `X₀` 를 경유하지 않는다. -/
theorem millennium_zero_gear_hub_flush [FiniteDimensional ℚ H] [Fintype κ]
    {Tstar : WithTop ℝ} {ens transfer slot gear : ℝ → ℝ}
    {D : Submodule 𝕜 E} {p : Seminorm 𝕜 D} {Dl : ∀ i, Submodule 𝕜 (F i)}
    {pl : ∀ i, Seminorm 𝕜 (Dl i)} {J : ∀ i, F i →ₗᵢ[𝕜] E} {μ₀ : ℝ} {w : H →ₗ[ℚ] β → ℚ}
    {L V : ℂ → ℂ} {c : ℂ} {dec : Set (α → Bool)} {NP : Set (Set α)} {red : Set α → Set α → Prop}
    {R : Set α}
    (S : RemainderSystem Tstar ens transfer slot gear D p Dl pl J μ₀ w L V c dec NP red R)
    (P : ∀ i, D → Dl i) (l : Filter ι) [l.NeBot] (z : κ → H) (r : ℕ) :
    (RiemannHypothesis ↔ ThroughZeroGear remHom₁) ∧
      (ThroughZeroGear (remHom₂ Tstar transfer gear) → Tstar = ⊤) ∧
      (ThroughZeroGear (remHom₃ D p Dl J S.embed P l) → variationalGap D p = (μ₀ : EReal)) ∧
      (ThroughZeroGear (remHom₄ w z) ↔ Submodule.span ℚ (Set.range z) = ⊤) ∧
      (ThroughZeroGear (remHom₅ L V r c) ↔ analyticOrderAt L 1 = r ∧
        ∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧ U 1 = c * V 1 ∧ ∀ᶠ s in 𝓝 (1 : ℂ), L s = (s - 1) ^ r * U s) ∧
      (∀ M : α → Bool, ¬ThroughZeroGear (remHom₆ R M) ↔ Rem₆ R M ≠ ∅) ∧
      (polyClass dec ≠ NP ↔ ∀ M ∈ dec, ¬ThroughZeroGear (remHom₆ R M)) := by
  obtain ⟨hL, hV, hc, hV1⟩ := S.analytic
  obtain ⟨hsub, hred, hR, hhard⟩ := S.complete
  have h6 : ∀ M : α → Bool, ThroughZeroGear (remHom₆ R M) ↔ Rem₆ R M = ∅ := fun M =>
    (residueHom_through_iff _).trans (errorIndicator_eq_zero_iff R M)
  refine ⟨riemannHypothesis_iff_seamResidueH_eq_zero.trans (residueHom_through_iff _).symm,
    fun h => ?_, fun h => ?_, ?_, ?_, fun M => not_congr (h6 M), ?_⟩
  -- 2. 나비에–스토크스: 창 유계인 이격 전달 잔차와 슬롯 수지
  · have hb : Rem₂ transfer gear ∈ windowBounded Tstar :=
      (QuotientAddGroup.eq_zero_iff _).1 ((residueHom_through_iff _).1 h)
    by_contra hne
    obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨C, hC⟩ := hb τ
    refine S.continuation τ hτ.symm ⟨ens 0 + 2 * (C + slot 0), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htlt : (t : WithTop ℝ) < Tstar := by
      rw [← hτ]
      exact WithTop.coe_lt_coe.mpr ht.2
    have h1 : transfer t - gear t ≤ C := (le_abs_self _).trans (hC t ht.1 ht.2 htlt)
    obtain ⟨h2, h3⟩ := S.slotBalance t ht.1
    have h4 := S.enstrophy t ht.1 htlt
    linarith
  -- 3. 양–밀스: 층의 간극에서 전체 간극으로
  · have hnull : Tendsto (fun i x => Rem₃ D p Dl J S.embed P x i) l (𝓝 0) :=
      (QuotientAddGroup.eq_zero_iff _).1 ((residueHom_through_iff _).1 h)
    have hrem : ∀ x : D, Tendsto (Rem₃ D p Dl J S.embed P x) l (𝓝 0) := fun x => by
      simpa using tendsto_pi_nhds.1 hnull x
    have hlow : ∀ i (y : Dl i), μ₀ * ‖(y : F i)‖ ^ 2 ≤ pl i y ^ 2 := by
      intro i y
      rcases (norm_nonneg (y : F i)).eq_or_lt with h0 | hpos
      · rw [← h0]
        nlinarith [sq_nonneg (pl i y)]
      · set u : Dl i := ((‖(y : F i)‖⁻¹ : ℝ) : 𝕜) • y with hu_def
        have hu : ‖(u : F i)‖ = 1 := by
          rw [hu_def, Submodule.coe_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne']
        have h : (μ₀ : EReal) ≤ ((pl i u ^ 2 : ℝ) : EReal) := by
          rw [← S.layerGap i]
          exact iInf_le (fun x : {x : Dl i // ‖(x : F i)‖ = 1} => ((pl i x.1 ^ 2 : ℝ) : EReal)) ⟨u, hu⟩
        rw [EReal.coe_le_coe_iff, hu_def, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos),
          mul_pow, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hpos 2)] at h
        exact h
    have hsq₁ : ∀ a b : ℝ, a ≤ Real.sqrt (a ^ 2 + b ^ 2) := fun a b =>
      (le_abs_self a).trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg b)))
    have hsq₂ : ∀ a b : ℝ, b ≤ Real.sqrt (a ^ 2 + b ^ 2) := fun a b =>
      (le_abs_self b).trans (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg a)))
    apply le_antisymm
    · obtain ⟨i⟩ := l.nonempty_of_neBot
      rw [← S.layerGap i]
      refine le_iInf fun y => (iInf_le _ ⟨⟨J i (y.1 : F i), S.embed i y.1⟩, ?_⟩).trans_eq ?_
      · show ((p ⟨J i (y.1 : F i), S.embed i y.1⟩ ^ 2 : ℝ) : EReal) = ((pl i y.1 ^ 2 : ℝ) : EReal)
        rw [S.energy]
      · show ‖J i (y.1 : F i)‖ = 1
        rw [(J i).norm_map]
        exact y.2
    · refine le_iInf fun x => ?_
      show (μ₀ : EReal) ≤ ((p x.1 ^ 2 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      have ha : Tendsto (fun i => ‖(x.1 : E) - J i (P i x.1 : F i)‖) l (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun i => hsq₁ _ _) (hrem x.1)
      have hb : Tendsto (fun i => p (x.1 - ⟨J i (P i x.1 : F i), S.embed i (P i x.1)⟩)) l (𝓝 0) :=
        squeeze_zero (fun _ => apply_nonneg _ _) (fun i => hsq₂ _ _) (hrem x.1)
      have hn : Tendsto (fun i => ‖(P i x.1 : F i)‖) l (𝓝 ‖(x.1 : E)‖) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ha)
        rw [← (J i).norm_map, Real.norm_eq_abs, norm_sub_rev (x.1 : E)]
        exact abs_norm_sub_norm_le _ _
      have hq : Tendsto (fun i => pl i (P i x.1)) l (𝓝 (p x.1)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hb)
        rw [← S.energy, Real.norm_eq_abs, map_sub_rev p x.1]
        exact abs_sub_map_le_sub p _ _
      rw [x.2] at hn
      simpa using le_of_tendsto_of_tendsto' ((hn.pow 2).const_mul μ₀) (hq.pow 2)
        fun i => hlow i (P i x.1)
  -- 4. 호지: 감김수 계수
  · have hcol : Set.range (windingMatrix w z).col = w '' Set.range z := by
      ext v
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨z a, ⟨a, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
    have hrank : (windingMatrix w z).rank = Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
      rw [Matrix.rank_eq_finrank_span_cols, hcol, ← Submodule.map_span]
      exact (Submodule.equivMapOfInjective w S.winding _).finrank_eq.symm
    rw [remHom₄, residueHom_through_iff, Nat.cast_eq_zero, Rem₄, hrank, Nat.sub_eq_zero_iff_le]
    exact ⟨fun h => Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h),
      fun h => le_of_eq (by rw [h, finrank_top])⟩
  -- 5. 버치–스위너턴다이어: 제거 가능 특이점
  · rw [remHom₅, residueHom_through_iff, QuotientAddGroup.eq_zero_iff]
    show Tendsto (Rem₅ L V r c) (𝓝[≠] (1 : ℂ)) (𝓝 0) ↔ _
    have hVne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), V s ≠ 0 :=
      (hV.continuousAt.eventually_ne hV1).filter_mono nhdsWithin_le_nhds
    have hVlim : Tendsto V (𝓝[≠] (1 : ℂ)) (𝓝 (V 1)) := hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpow : ∀ s : ℂ, s ≠ 1 → (s - 1) ^ r ≠ 0 := fun s hs => pow_ne_zero r (sub_ne_zero.mpr hs)
    constructor
    · intro h
      have hq0 : Tendsto (fun s => L s / ((s - 1) ^ r * V s)) (𝓝[≠] (1 : ℂ)) (𝓝 c) := by
        simpa [Rem₅] using h.add_const c
      have hq : Tendsto (fun s => L s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ)) (𝓝 (c * V 1)) := by
        refine (hq0.mul hVlim).congr' ?_
        filter_upwards [hVne] with s hv
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv]
      set U : ℂ → ℂ := Function.update (fun s => L s / (s - 1) ^ r) 1 (c * V 1) with hU
      have hUne : ∀ s, s ≠ 1 → U s = L s / (s - 1) ^ r := fun s hs => by
        rw [hU, Function.update_of_ne hs]
      have hUan : AnalyticAt ℂ U 1 := by
        refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
          (by rw [hU]; exact continuousAt_update_same.mpr hq)
        filter_upwards [hL.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with s hs hne
        refine (hs.differentiableAt.div ((differentiableAt_id.sub_const 1).pow r) (hpow s hne))
          |>.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hne] with u hu
        exact hUne u hu
      have hL1 : L 1 = (1 - 1 : ℂ) ^ r * (c * V 1) := by
        have h1 : Tendsto (fun s : ℂ => (s - 1) ^ r * (L s / (s - 1) ^ r)) (𝓝[≠] (1 : ℂ))
            (𝓝 ((1 - 1 : ℂ) ^ r * (c * V 1))) :=
          ((((continuous_id.sub continuous_const).pow r).continuousAt (x := (1 : ℂ))).tendsto.mono_left
            nhdsWithin_le_nhds).mul hq
        refine tendsto_nhds_unique (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (h1.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with s hne
        exact mul_div_cancel₀ _ (hpow s hne)
      have hfac : ∀ s, L s = (s - 1) ^ r * U s := fun s => by
        by_cases hs : s = 1
        · rw [hs, hU, Function.update_self]
          exact hL1
        · rw [hUne s hs, mul_div_cancel₀ _ (hpow s hs)]
      have hU1 : U 1 = c * V 1 := by rw [hU, Function.update_self]
      refine ⟨hL.analyticOrderAt_eq_natCast.mpr ⟨U, hUan, hU1 ▸ mul_ne_zero hc hV1,
        Eventually.of_forall fun s => by rw [hfac s, smul_eq_mul]⟩, U, hUan, hU1, Eventually.of_forall hfac⟩
    · rintro ⟨-, U, hU, hU1, hfac⟩
      have h := ((hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div hVlim hV1).sub_const c
      rw [hU1, mul_div_cancel_right₀ c hV1, sub_self] at h
      refine h.congr' ?_
      filter_upwards [hfac.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hne
      rw [Pi.div_apply, Rem₅, hs, mul_div_mul_left _ _ (hpow s hne)]
  -- 6. P 대 NP: 판정 오차
  · constructor
    · intro hne M hM hM0
      exact hne (Set.Subset.antisymm hsub fun Q hQ =>
        hred Q R (hhard Q hQ) ⟨M, hM, (h6 M).1 hM0⟩)
    · intro h heq
      obtain ⟨M, hM, h0⟩ : R ∈ polyClass dec := by
        rw [heq]
        exact hR
      exact h M hM ((h6 M).2 h0)

end Residues

/-! ## 6. 제3장 여섯 보조정리와의 접합 -/

section HexaLink

open MeasureTheory Set

variable {H : Type*} [AddCommGroup H] [Module ℚ H] {β κ α : Type*}

/-! ### 6.1 리만 가설 (L1) -/

open Gear.PD.Ch2.RH in
/-- 제3장의 가중 측도 `μ = r⁻² dr` 는 `H_*` 의 측도 `muStar` 와 같다. -/
theorem hexa_μ_eq_muStar : Gear.PD.Ch2.HexaReduction.μ = muStar := by
  rw [Gear.PD.Ch2.HexaReduction.μ, Gear.PD.Ch2.HexaReduction.ν, muStar]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [dens_coe, Real.rpow_neg (le_of_lt (mem_Ioi.1 hr)), Real.rpow_two]

open Gear.PD.Ch2.RH in
theorem hexa_measurePreserving_muStar :
    MeasurePreserving (fun r : ℝ => 1 / r) muStar Gear.PD.Ch2.HexaReduction.ν := by
  rw [← hexa_μ_eq_muStar]
  exact Gear.PD.Ch2.HexaReduction.measurePreserving_one_div

/-- 역수 반사의 선형 등거리 동형 `L²(ν) ≃ₗᵢ[ℝ] L²(μ)`. -/
noncomputable def hexaInvEquiv : Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν ≃ₗᵢ[ℝ] Lp ℝ 2 Gear.PD.Ch2.HexaReduction.μ :=
  LinearIsometryEquiv.ofSurjective Gear.PD.Ch2.HexaReduction.invOp fun g =>
    ⟨Gear.PD.Ch2.HexaReduction.invOp' g, Gear.PD.Ch2.HexaReduction.invOp_invOp' g⟩

open Gear.PD.Ch2.RH in
/-- 실수 값 `L²(muStar)` 의 복소화 `f ↦ (f : ℂ)` (실선형 등거리). -/
noncomputable def complexifyLp : Lp ℝ 2 muStar →ₗᵢ[ℝ] Hstar where
  toLinearMap := Complex.ofRealCLM.compLpₗ 2 muStar
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM f] with x hx
    simp only [ContinuousLinearMap.compLpₗ_apply]
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]

open Gear.PD.Ch2.RH in
/-- `L²(ν) → H_*`, `f ↦ (f ∘ (1/·) : ℂ)`: 역수 반사와 복소화의 합성 (실선형 등거리). -/
noncomputable def hexaToHstar : Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν →ₗᵢ[ℝ] Hstar :=
  complexifyLp.comp (Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ => 1 / r) hexa_measurePreserving_muStar)

open Gear.PD.Ch2.RH in
theorem hexaToHstar_ae (f : Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν) {g : ℝ → ℝ}
    (hfg : f =ᵐ[Gear.PD.Ch2.HexaReduction.ν] g) : hexaToHstar f =ᵐ[muStar] fun r => ((g (1 / r) : ℝ) : ℂ) := by
  have h1 := ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM
    (Lp.compMeasurePreserving (fun r : ℝ => 1 / r) hexa_measurePreserving_muStar f)
  have h2 := Lp.coeFn_compMeasurePreserving f hexa_measurePreserving_muStar
  have h3 : (⇑f ∘ fun r : ℝ => 1 / r) =ᵐ[muStar] g ∘ fun r : ℝ => 1 / r :=
    QuasiMeasurePreserving.ae_eq_comp hexa_measurePreserving_muStar.quasiMeasurePreserving hfg
  filter_upwards [h1, h2, h3] with r a b c
  change (Complex.ofRealCLM.compLp
    (Lp.compMeasurePreserving (fun r : ℝ => 1 / r) hexa_measurePreserving_muStar f)) r = _
  rw [a, Complex.ofRealCLM_apply, b]
  exact congrArg (fun t : ℝ => (t : ℂ)) c

open Gear.PD.Ch2.RH in
theorem hexaToHstar_χL : hexaToHstar Gear.PD.Ch2.HexaReduction.χL = hLp := by
  apply Lp.ext
  filter_upwards [hexaToHstar_ae Gear.PD.Ch2.HexaReduction.χL Gear.PD.Ch2.HexaReduction.memLp_χ.coeFn_toLp,
    memLp_h.coeFn_toLp] with r a b
  change _ = (memLp_h.toLp fun r => (hFn r : ℂ)) r
  rw [a, b]
  have h := congrFun Gear.PD.Ch2.HexaReduction.χ_comp_one_div r
  rw [h]
  simp [Gear.PD.Ch2.HexaReduction.hInd, hFn, Set.indicator_apply]

open Gear.PD.Ch2.RH in
theorem hexa_γ_one_div_ae {d : ℕ} (hd : 0 < d) :
    ∀ᵐ r ∂muStar, Gear.PD.Ch2.HexaReduction.γ d (1 / r) = gammaFn d r := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  have hc1 : {r : ℝ | Int.fract r = 0}.Countable :=
    (countable_range (Int.cast : ℤ → ℝ)).mono fun r hr => Int.fract_eq_zero_iff.1 hr
  have hc2 : {r : ℝ | Int.fract (r / d) = 0}.Countable := by
    refine (countable_range fun n : ℤ => (d : ℝ) * n).mono fun r hr => ?_
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 hr
    refine ⟨n, ?_⟩
    simp only at hn ⊢
    rw [hn]
    field_simp
  have hvol : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), Int.fract r ≠ 0 ∧ Int.fract (r / d) ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun r hr => ?_) ((hc1.union hc2).measure_zero volume)
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hr
    exact hr
  have hmu : ∀ᵐ r : ℝ ∂muStar, Int.fract r ≠ 0 ∧ Int.fract (r / d) ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae hvol)
  filter_upwards [hmu, ae_muStar_pos] with r h12 hr
  obtain ⟨h1, h2⟩ := h12
  have hr0 : r ≠ 0 := hr.ne'
  have e1 : 1 / ((d : ℝ) * (1 / r)) = r / d := by field_simp
  have e2 : 1 / (1 / r) = r := one_div_one_div r
  simp only [Gear.PD.Ch2.HexaReduction.γ, gammaFn, tauBar, e1, e2, h1, h2, ↓reduceIte]
  rfl

open Gear.PD.Ch2.RH in
theorem hexaToHstar_γL {d : ℕ} (hd : 0 < d) : hexaToHstar (Gear.PD.Ch2.HexaReduction.γL d) = gammaLp d := by
  apply Lp.ext
  have h2 : gammaLp d = (memLp_gamma hd).toLp _ := by simp [gammaLp, hd]
  rw [h2]
  filter_upwards [hexaToHstar_ae (Gear.PD.Ch2.HexaReduction.γL d) (Gear.PD.Ch2.HexaReduction.memLp_γ d).coeFn_toLp,
    hexa_γ_one_div_ae hd, (memLp_gamma hd).coeFn_toLp] with r a b c
  rw [a, c, b]

open Gear.PD.Ch2.RH in
theorem hexaToHstar_mem_W {K : ℕ} {g : Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν} (hg : g ∈ Gear.PD.Ch2.HexaReduction.W K) :
    hexaToHstar g ∈ W K := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨d, hd, rfl⟩
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_coe.1 hd)
    rw [hexaToHstar_γL hd0]
    exact Submodule.subset_span ⟨d, hd, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    have hsmul : c • hexaToHstar x = (c : ℂ) • hexaToHstar x := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c (hexaToHstar x), Lp.coeFn_smul (c : ℂ) (hexaToHstar x)]
        with r h1 h2
      rw [h1, h2]
      exact (Complex.coe_smul _ _).symm
    rw [hsmul]
    exact Submodule.smul_mem _ (c : ℂ) hx

open Gear.PD.Ch2.RH in
/-- `H_*` 의 거리열은 제3장의 `d_K` 를 넘지 않는다. -/
theorem dK_le_hexa_infDist (K : ℕ) :
    dK K ≤ Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) := by
  rw [Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
  intro g hg
  have hmem := hexaToHstar_mem_W hg
  calc dK K ≤ ‖hLp - hexaToHstar g‖ :=
        ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ (⟨hexaToHstar g, hmem⟩ : W K)
    _ = ‖hexaToHstar (Gear.PD.Ch2.HexaReduction.χL - g)‖ := by rw [map_sub, hexaToHstar_χL]
    _ = dist Gear.PD.Ch2.HexaReduction.χL g := by rw [hexaToHstar.norm_map, dist_eq_norm]

open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.SeamResidue in
/-- **리만 가설 (L1).** 폐포 입력 `χ ∈ closure span {ρ_a}` 에서 `d_K → 0`, `H_*` 의 거리열 `→ 0`,
`remHom₁` 의 허브 경유, `r_h = 0`, 리만 가설. -/
theorem rh_hexa_reduction
    (hχ : Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a | Squarefree a}) :
      Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν))) :
    (∀ f g : Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν, inner ℝ (hexaInvEquiv f) (hexaInvEquiv g) = inner ℝ f g) ∧
      Tendsto (fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set _)) atTop (𝓝 0) ∧
      Tendsto dK atTop (𝓝 0) ∧ ThroughZeroGear remHom₁ ∧ seamResidueH = 0 ∧ RiemannHypothesis := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hL1⟩ := Gear.PD.Ch2.HexaReduction.L1
  have hd := (hL1 hχ).1
  have hdK : Tendsto dK atTop (𝓝 0) := squeeze_zero dK_nonneg dK_le_hexa_infDist hd
  have hhub : ThroughZeroGear remHom₁ := (fivefold_zero_gear_hub_iff.out 1 5).2 hdK
  have hres : seamResidueH = 0 := (residueHom_through_iff _).1 hhub
  exact ⟨fun f g => hexaInvEquiv.inner_map_map f g, hd, hdK, hhub, hres,
    riemannHypothesis_iff_seamResidueH_eq_zero.2 hres⟩

/-! ### 6.2 나비에–스토크스 (L2) -/

/-- 중점 결손 `δ_{1/2}` 이 사라지는 `A` 에서 중점 한 걸음 `y - x = θ A ((x + y) / 2)` 은 노름을 보존한다. -/
theorem ns_midpoint_energy {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : X →L[ℝ] X)
    (hmid : ∀ (Z : X) (θ : ℝ), ‖Z + (1 / 2 : ℝ) • (θ • A Z)‖ ^ 2 - ‖Z - (1 / 2 : ℝ) • (θ • A Z)‖ ^ 2 = 0)
    (x y : X) (θ : ℝ) (hxy : y - x = θ • A ((1 / 2 : ℝ) • (x + y))) : ‖y‖ = ‖x‖ := by
  have h0 := hmid ((1 / 2 : ℝ) • (x + y)) θ
  rw [← hxy] at h0
  have ey : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (y - x) = y := by module
  have ex : (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (y - x) = x := by module
  rw [ey, ex] at h0
  have h2 : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- 나비에–스토크스의 이격 전달 잔차가 창 유계이면 `T* = ⊤` (엔스트로피 부등식, 연장 판정, 슬롯 수지). -/
theorem tstar_eq_top_of_windowBounded {Tstar : WithTop ℝ} {ens transfer slot gear : ℝ → ℝ}
    (henst : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tstar → ens t ≤ ens 0 + 2 * transfer t)
    (hcont : ∀ τ : ℝ, Tstar = (τ : WithTop ℝ) → ¬BddAbove (ens '' Set.Ico 0 τ))
    (hslot : ∀ t, 0 ≤ t → 0 ≤ slot t ∧ slot t = slot 0 - gear t)
    (hb : Rem₂ transfer gear ∈ windowBounded Tstar) : Tstar = ⊤ := by
  by_contra hne
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨C, hC⟩ := hb τ
  refine hcont τ hτ.symm ⟨ens 0 + 2 * (C + slot 0), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htlt : (t : WithTop ℝ) < Tstar := by
    rw [← hτ]
    exact WithTop.coe_lt_coe.mpr ht.2
  have h1 : transfer t - gear t ≤ C := (le_abs_self _).trans (hC t ht.1 ht.2 htlt)
  obtain ⟨h2, h3⟩ := hslot t ht.1
  have h4 := henst t ht.1 htlt
  linarith

/-- **나비에–스토크스 (L2).** 두 비음수 슬롯 (내주는 슬롯 `e`, 받는 슬롯 `e'`) 의 순환과 반대칭 전달에서
기어 전달량의 창 유계, 전달 입력 아래의 허브 경유와 `T* = ⊤`. -/
theorem ns_hexa_reduction {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : X →L[ℝ] X) (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    {Tstar : WithTop ℝ} {ens transfer slot gear recv : ℝ → ℝ}
    (henst : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tstar → ens t ≤ ens 0 + 2 * transfer t)
    (hcont : ∀ τ : ℝ, Tstar = (τ : WithTop ℝ) → ¬BddAbove (ens '' Set.Ico 0 τ))
    (hslot : ∀ t, 0 ≤ t → 0 ≤ slot t ∧ slot t = slot 0 - gear t)
    (hrecv : ∀ t ≥ 0, recv t = recv 0 + gear t) (hrecv' : ∀ t ≥ 0, 0 ≤ recv t)
    (htr : transfer ∈ windowBounded Tstar) :
    (∀ (x y : X) (θ : ℝ), y - x = θ • A ((1 / 2 : ℝ) • (x + y)) → ‖y‖ = ‖x‖) ∧
      (∀ t ≥ 0, -recv 0 ≤ gear t ∧ gear t ≤ slot 0) ∧ gear ∈ windowBounded Tstar ∧
      ThroughZeroGear (remHom₂ Tstar transfer gear) ∧ Tstar = ⊤ := by
  obtain ⟨hmid, hb, -⟩ := Gear.PD.Ch2.HexaReduction.L2 A hA recv slot gear hrecv hrecv'
    (fun t ht => (hslot t ht).2) (fun t ht => (hslot t ht).1)
  have hgear : gear ∈ windowBounded Tstar := fun _ =>
    ⟨max (recv 0) (slot 0), fun t ht _ _ => abs_le.2
      ⟨by linarith [(hb t ht).1, le_max_left (recv 0) (slot 0)],
        by linarith [(hb t ht).2, le_max_right (recv 0) (slot 0)]⟩⟩
  have hrem : Rem₂ transfer gear ∈ windowBounded Tstar := sub_mem htr hgear
  exact ⟨fun x y θ hxy => ns_midpoint_energy A hmid x y θ hxy, hb, hgear,
    (residueHom_through_iff _).2 ((QuotientAddGroup.eq_zero_iff _).2 hrem),
    tstar_eq_top_of_windowBounded henst hcont hslot hrem⟩

/-! ### 6.3 양–밀스 (L3) -/

/-- 실수 계수에서 확장 실수 간극이 `m` 이면 제3장의 실수 간극도 `m` 이다. -/
theorem varGap_eq_of_variationalGap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} {p : Seminorm ℝ D} {m : ℝ} (h : variationalGap D p = (m : EReal)) :
    Gear.PD.Ch2.HexaReduction.varGap D p = m := by
  have hne : Nonempty {x : D // ‖(x : E)‖ = 1} := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [variationalGap, iInf_of_empty] at h
    exact EReal.top_ne_coe m h
  obtain ⟨⟨x₀, hx₀⟩⟩ := hne
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, x₀, hx₀, rfl⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : variationalGap D p ≤ ((p x ^ 2 : ℝ) : EReal) :=
      iInf_le (fun y : {y : D // ‖(y : E)‖ = 1} => ((p y.1 ^ 2 : ℝ) : EReal)) ⟨x, hx⟩
    rw [h] at h1
    exact EReal.coe_le_coe_iff.1 h1
  · intro w hw
    have h1 : variationalGap D p < (w : EReal) := by
      rw [h]
      exact EReal.coe_lt_coe_iff.2 hw
    obtain ⟨⟨x, hx⟩, hxw⟩ := iInf_lt_iff.1 h1
    exact ⟨_, ⟨x, hx, rfl⟩, EReal.coe_lt_coe_iff.1 hxw⟩

/-- `ℤ_M` 의 캐리 합 (`L3_carry`) 은 기어 캐리 `c_M(k, 1)` 의 합이다. -/
theorem sum_carry_one_of_hexa (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    ∑ k : Fin M, Omega.carry k 1 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have h := (Gear.PD.Ch2.HexaReduction.L3_carry (m + 1) hM).1
  have h1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  simp only [Omega.carry, h1]
  exact_mod_cast h

/-- **양–밀스 (L3).** 기어 캐리 합의 비소거와 절단 잔차의 소멸 입력에서 전체 변분 간극 `Δ(D, p) = μ₀` 와
`remHom₃` 의 허브 경유. -/
theorem ym_hexa_reduction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {D : Submodule ℝ E} {p : Seminorm ℝ D} {Dl : ∀ i, Submodule ℝ (F i)}
    {pl : ∀ i, Seminorm ℝ (Dl i)} {J : ∀ i, F i →ₗᵢ[ℝ] E} (hmap : ∀ i (y : Dl i), J i (y : F i) ∈ D)
    (henergy : ∀ i (y : Dl i), p ⟨J i (y : F i), hmap i y⟩ = pl i y)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hgap : ∀ i, variationalGap (Dl i) (pl i) = (μ₀ : EReal))
    (P : ∀ i, D → Dl i) (l : Filter ι) [l.NeBot]
    (hrem : ∀ x : D, Tendsto (Rem₃ D p Dl J hmap P x) l (𝓝 0)) :
    (∀ (M : ℕ) [NeZero M], 2 ≤ M → (∑ k : ZMod M, (k.val + 1) / M) = 1 ∧ 1 % M ≠ 0 ∧
        ∑ k : Fin M, Omega.carry k 1 = 1) ∧
      Gear.PD.Ch2.HexaReduction.varGap D p = μ₀ ∧ ThroughZeroGear (remHom₃ D p Dl J hmap P l) := by
  obtain ⟨hcarry, hgapR⟩ := Gear.PD.Ch2.HexaReduction.L3 p l Dl pl J hmap P henergy hμ₀
    (fun i => varGap_eq_of_variationalGap_eq (hgap i)) hrem
  refine ⟨fun M _ hM => ⟨(hcarry M hM).1, (hcarry M hM).2.2, sum_carry_one_of_hexa M hM⟩, hgapR, ?_⟩
  rw [remHom₃, residueHom_through_iff, QuotientAddGroup.eq_zero_iff]
  exact tendsto_pi_nhds.2 fun x => hrem x

/-! ### 6.4 호지 (L4) -/

/-- 단사인 감김수 좌표에서 `rank 𝖶 = dim span_ℚ {z_α}`. -/
theorem windingMatrix_rank [FiniteDimensional ℚ H] [Fintype κ] {w : H →ₗ[ℚ] β → ℚ}
    (hw : Function.Injective w) (z : κ → H) :
    (windingMatrix w z).rank = Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
  have hcol : Set.range (windingMatrix w z).col = w '' Set.range z := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨z a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, hcol, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective w hw _).finrank_eq.symm

/-- **호지 (L4).** 계수 결손 `Rem₄ = dim H - dim span {z_α}` 이고, `Rem₄ = 0 ↔ C = H ↔ remHom₄` 의 허브 경유. -/
theorem hodge_hexa_reduction [FiniteDimensional ℚ H] [Fintype κ] {w : H →ₗ[ℚ] β → ℚ}
    (hw : Function.Injective w) (z : κ → H) :
    Rem₄ w z = Module.finrank ℚ H - Module.finrank ℚ (Submodule.span ℚ (Set.range z)) ∧
      (Rem₄ w z = 0 ↔ Submodule.span ℚ (Set.range z) = ⊤) ∧
      (ThroughZeroGear (remHom₄ w z) ↔ Submodule.span ℚ (Set.range z) = ⊤) := by
  have hR : Rem₄ w z = Module.finrank ℚ H - Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
    rw [Rem₄, windingMatrix_rank hw]
  have h4 : Rem₄ w z = 0 ↔ Submodule.span ℚ (Set.range z) = ⊤ := by
    rw [hR]
    exact Gear.PD.Ch2.HexaReduction.L4 _
  refine ⟨hR, h4, ?_⟩
  rw [remHom₄, residueHom_through_iff, Nat.cast_eq_zero]
  exact h4

/-! ### 6.5 버치–스위너턴다이어 (L5) -/

/-- **버치–스위너턴다이어 (L5).** 약분 잔차의 소멸 입력에서 `L = (s - 1)^r U`, `U(1) = c V(1)`,
`ord_{s=1} L = r`, `remHom₅` 의 허브 경유. -/
theorem bsd_hexa_reduction {L V : ℂ → ℂ} {c : ℂ} {r : ℕ} (hL : AnalyticAt ℂ L 1)
    (hV : AnalyticAt ℂ V 1) (hc : c ≠ 0) (hV1 : V 1 ≠ 0)
    (hlim : Tendsto (Rem₅ L V r c) (𝓝[≠] (1 : ℂ)) (𝓝 0)) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧ U 1 = c * V 1 ∧ (∀ s, L s = (s - 1) ^ r * U s) ∧
      analyticOrderAt L 1 = r ∧ ThroughZeroGear (remHom₅ L V r c) := by
  obtain ⟨U, hUan, hU1, -, hglob⟩ := Gear.PD.Ch2.HexaReduction.L5
    (hL.eventually_analyticAt.filter_mono nhdsWithin_le_nhds) hV.continuousAt hV1 hlim
  have hfac := hglob hL.continuousAt
  refine ⟨U, hUan, hU1, hfac, hL.analyticOrderAt_eq_natCast.mpr ⟨U, hUan, hU1 ▸ mul_ne_zero hc hV1,
    Eventually.of_forall fun s => by rw [hfac s, smul_eq_mul]⟩, ?_⟩
  rw [remHom₅, residueHom_through_iff, QuotientAddGroup.eq_zero_iff]
  exact hlim

/-! ### 6.6 P 대 NP (L6) -/

/-- **P 대 NP (L6).** `remHom₆` 이 허브를 경유하지 않는다 `↔ Rem₆ ≠ ∅ ↔` 지시 함수 차이의 오른쪽 곱
준동형이 어떤 입력에서 `0` 이 아니다. -/
theorem pnp_hexa_reduction (S : Set α) (M : α → Bool) [DecidablePred (· ∈ S)] :
    (¬ThroughZeroGear (remHom₆ S M) ↔ Rem₆ S M ≠ ∅) ∧
      (Rem₆ S M ≠ ∅ ↔ ∃ x, AddMonoidHom.mulRight
        ((if M x = true then (1 : ℤ) else 0) - if x ∈ S then 1 else 0) ≠ 0) := by
  refine ⟨not_congr ((residueHom_through_iff _).trans (errorIndicator_eq_zero_iff S M)), ?_⟩
  have h : Rem₆ S M ≠ ∅ ↔ ∃ x, (M x = true) ≠ (x ∈ S) := by
    rw [← Set.nonempty_iff_ne_empty]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, fun he => hx (eq_iff_iff.1 he)⟩,
      fun ⟨x, hx⟩ => ⟨x, fun he => hx (eq_iff_iff.2 he)⟩⟩
  exact h.trans (Gear.PD.Ch2.HexaReduction.L6 (fun x => M x = true) (· ∈ S))

/-! ### 6.7 통합 -/

open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.SeamResidue Classical in
/-- **여섯 잔차의 환원 완결.** 잔차계와 세 구조 입력 (반대칭 전달 `A`, 받는 슬롯, `μ₀ > 0`) 아래에서 여섯 최종 입력
(바에즈–두아르테 폐포, 전달량의 창 유계, 절단 잔차의 소멸, 계수 결손의 소멸, 약분 잔차의 소멸, 판정 오차의
존재) 이 여섯 결론을 준다. 중간 단계는 제3장의 `L1`–`L6` 과 영기어 허브로 닫는다. -/
theorem millennium_hexa_reduction_complete [FiniteDimensional ℚ H] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {Tstar : WithTop ℝ} {ens transfer slot gear : ℝ → ℝ}
    {D : Submodule ℝ E} {p : Seminorm ℝ D} {Dl : ∀ i, Submodule ℝ (F i)}
    {pl : ∀ i, Seminorm ℝ (Dl i)} {J : ∀ i, F i →ₗᵢ[ℝ] E} {μ₀ : ℝ} {w : H →ₗ[ℚ] β → ℚ}
    {L V : ℂ → ℂ} {c : ℂ} {dec : Set (α → Bool)} {NP : Set (Set α)} {red : Set α → Set α → Prop}
    {R : Set α}
    (S : RemainderSystem Tstar ens transfer slot gear D p Dl pl J μ₀ w L V c dec NP red R)
    (P : ∀ i, D → Dl i) (l : Filter ι) [l.NeBot] (z : κ → H) (r : ℕ)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (A : X →L[ℝ] X)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    {recv : ℝ → ℝ} (hrecv : ∀ t ≥ 0, recv t = recv 0 + gear t) (hrecv' : ∀ t ≥ 0, 0 ≤ recv t)
    (hμ₀ : 0 < μ₀)
    (h₁ : Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a | Squarefree a}) :
      Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)))
    (h₂ : transfer ∈ windowBounded Tstar)
    (h₃ : ∀ x : D, Tendsto (Rem₃ D p Dl J S.embed P x) l (𝓝 0))
    (h₄ : Rem₄ w z = 0)
    (h₅ : Tendsto (Rem₅ L V r c) (𝓝[≠] (1 : ℂ)) (𝓝 0))
    (h₆ : ∀ M ∈ dec, Rem₆ R M ≠ ∅) :
    (RiemannHypothesis ∧ ThroughZeroGear remHom₁ ∧ Tendsto dK atTop (𝓝 0) ∧
      Tendsto (fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set _)) atTop (𝓝 0)) ∧
    ((∀ (x y : X) (θ : ℝ), y - x = θ • A ((1 / 2 : ℝ) • (x + y)) → ‖y‖ = ‖x‖) ∧
      gear ∈ windowBounded Tstar ∧ ThroughZeroGear (remHom₂ Tstar transfer gear) ∧ Tstar = ⊤) ∧
    ((∀ (M : ℕ) [NeZero M], 2 ≤ M → 1 % M ≠ 0 ∧ ∑ k : Fin M, Omega.carry k 1 = 1) ∧
      Gear.PD.Ch2.HexaReduction.varGap D p = μ₀ ∧ variationalGap D p = (μ₀ : EReal) ∧
      ThroughZeroGear (remHom₃ D p Dl J S.embed P l)) ∧
    (Submodule.span ℚ (Set.range z) = ⊤ ∧ ThroughZeroGear (remHom₄ w z)) ∧
    (analyticOrderAt L 1 = r ∧
      (∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧ U 1 = c * V 1 ∧ ∀ s, L s = (s - 1) ^ r * U s) ∧
      ThroughZeroGear (remHom₅ L V r c)) ∧
    ((∀ M ∈ dec, ¬ThroughZeroGear (remHom₆ R M) ∧ ∃ x, AddMonoidHom.mulRight
        ((if M x = true then (1 : ℤ) else 0) - if x ∈ R then 1 else 0) ≠ 0) ∧
      polyClass dec ≠ NP) := by
  have hflush := millennium_zero_gear_hub_flush S P l z r
  obtain ⟨hL, hV, hc, hV1⟩ := S.analytic
  obtain ⟨-, hd, hdK, hhub₁, -, hRH⟩ := rh_hexa_reduction h₁
  obtain ⟨hcons, -, hgear, hhub₂, htop⟩ := ns_hexa_reduction A hA
    S.enstrophy S.continuation S.slotBalance hrecv hrecv' h₂
  obtain ⟨hcarry, hgapR, hhub₃⟩ := ym_hexa_reduction S.embed S.energy hμ₀ S.layerGap P l h₃
  obtain ⟨-, h4, hhub₄⟩ := hodge_hexa_reduction S.winding z
  obtain ⟨U, hU, hU1, hfac, hord, hhub₅⟩ := bsd_hexa_reduction hL hV hc hV1 h₅
  have h6 : ∀ M ∈ dec, ¬ThroughZeroGear (remHom₆ R M) ∧ ∃ x, AddMonoidHom.mulRight
      ((if M x = true then (1 : ℤ) else 0) - if x ∈ R then 1 else 0) ≠ 0 := fun M hM =>
    ⟨(pnp_hexa_reduction R M).1.2 (h₆ M hM), (pnp_hexa_reduction R M).2.1 (h₆ M hM)⟩
  exact ⟨⟨hRH, hhub₁, hdK, hd⟩,
    ⟨hcons, hgear, hhub₂, htop⟩,
    ⟨fun M _ hM => (hcarry M hM).2, hgapR, hflush.2.2.1 hhub₃, hhub₃⟩,
    ⟨h4.1 h₄, hhub₄.2 (h4.1 h₄)⟩,
    ⟨hord, ⟨U, hU, hU1, hfac⟩, hhub₅⟩,
    ⟨h6, (hflush.2.2.2.2.2.2).2 fun M hM => (h6 M hM).1⟩⟩

/-! ### 6.8 영기어 이음매와 폐포 입력의 동치 -/

section SeamClosure

open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.SeamResidue

/-- 역수 반사 `r ↦ 1/r` 는 `ν` 를 `muStar` 로 옮긴다. -/
theorem hexa_measurePreserving_inv :
    MeasurePreserving (fun r : ℝ => 1 / r) Gear.PD.Ch2.HexaReduction.ν muStar := by
  rw [← hexa_μ_eq_muStar]
  exact Gear.PD.Ch2.HexaReduction.measurePreserving_one_div'

/-- **실수부 되돌림** `H_* → L²(ν)`, `u ↦ Re (u ∘ (1/·))`. -/
noncomputable def reBack : Hstar →L[ℝ] Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ => 1 / r) hexa_measurePreserving_inv).toContinuousLinearMap.comp
    (Complex.reCLM.compLpL 2 muStar)

/-- 허수부 되돌림 `H_* → L²(ν)`, `u ↦ Im (u ∘ (1/·))`. -/
noncomputable def imBack : Hstar →L[ℝ] Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ => 1 / r) hexa_measurePreserving_inv).toContinuousLinearMap.comp
    (Complex.imCLM.compLpL 2 muStar)

theorem reBack_ae (u : Hstar) : reBack u =ᵐ[Gear.PD.Ch2.HexaReduction.ν] fun x => (u (1 / x)).re := by
  have h1 := Lp.coeFn_compMeasurePreserving (Complex.reCLM.compLpL 2 muStar u) hexa_measurePreserving_inv
  have h2 := hexa_measurePreserving_inv.quasiMeasurePreserving.ae_eq_comp
    (ContinuousLinearMap.coeFn_compLpL Complex.reCLM u)
  filter_upwards [h1, h2] with x a b
  exact a.trans b

theorem imBack_ae (u : Hstar) : imBack u =ᵐ[Gear.PD.Ch2.HexaReduction.ν] fun x => (u (1 / x)).im := by
  have h1 := Lp.coeFn_compMeasurePreserving (Complex.imCLM.compLpL 2 muStar u) hexa_measurePreserving_inv
  have h2 := hexa_measurePreserving_inv.quasiMeasurePreserving.ae_eq_comp
    (ContinuousLinearMap.coeFn_compLpL Complex.imCLM u)
  filter_upwards [h1, h2] with x a b
  exact a.trans b

/-- 실수부 되돌림은 노름을 늘리지 않는다. -/
theorem norm_reBack_le (u : Hstar) : ‖reBack u‖ ≤ ‖u‖ := by
  show ‖(Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ => 1 / r) hexa_measurePreserving_inv)
    (Complex.reCLM.compLpL 2 muStar u)‖ ≤ ‖u‖
  rw [LinearIsometry.norm_map]
  have hre : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
  calc ‖Complex.reCLM.compLpL 2 muStar u‖ ≤ ‖Complex.reCLM‖ * ‖u‖ :=
        ContinuousLinearMap.norm_compLp_le _ _
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hre (norm_nonneg _)
    _ = ‖u‖ := one_mul _

/-- 실수부 되돌림은 `hexaToHstar` 의 왼쪽 역이다. -/
theorem reBack_hexaToHstar (f : Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν) : reBack (hexaToHstar f) = f := by
  apply Lp.ext
  have hc := hexa_measurePreserving_inv.quasiMeasurePreserving.ae_eq_comp
    (hexaToHstar_ae f (EventuallyEq.refl _ _))
  filter_upwards [reBack_ae (hexaToHstar f), hc] with x a b
  rw [a]
  have b' : (hexaToHstar f) (1 / x) = ((f (1 / (1 / x)) : ℝ) : ℂ) := b
  rw [b', one_div_one_div, Complex.ofReal_re]

theorem imBack_hexaToHstar (f : Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν) : imBack (hexaToHstar f) = 0 := by
  apply Lp.ext
  have hc := hexa_measurePreserving_inv.quasiMeasurePreserving.ae_eq_comp
    (hexaToHstar_ae f (EventuallyEq.refl _ _))
  filter_upwards [imBack_ae (hexaToHstar f), hc, Lp.coeFn_zero ℝ 2 Gear.PD.Ch2.HexaReduction.ν] with x a b c
  rw [a, c]
  have b' : (hexaToHstar f) (1 / x) = ((f (1 / (1 / x)) : ℝ) : ℂ) := b
  rw [b', Complex.ofReal_im, Pi.zero_apply]

theorem reBack_smul (c : ℂ) (u : Hstar) :
    reBack (c • u) = c.re • reBack u - c.im • imBack u := by
  apply Lp.ext
  have hs := hexa_measurePreserving_inv.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)
  filter_upwards [reBack_ae (c • u), reBack_ae u, imBack_ae u, hs,
    Lp.coeFn_sub (c.re • reBack u) (c.im • imBack u), Lp.coeFn_smul c.re (reBack u),
    Lp.coeFn_smul c.im (imBack u)] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h5, Pi.sub_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h2, h3, smul_eq_mul, smul_eq_mul]
  have h4' : (c • u) (1 / x) = c * u (1 / x) := h4
  rw [h4', Complex.mul_re]

theorem imBack_smul (c : ℂ) (u : Hstar) :
    imBack (c • u) = c.re • imBack u + c.im • reBack u := by
  apply Lp.ext
  have hs := hexa_measurePreserving_inv.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)
  filter_upwards [imBack_ae (c • u), reBack_ae u, imBack_ae u, hs,
    Lp.coeFn_add (c.re • imBack u) (c.im • reBack u), Lp.coeFn_smul c.re (imBack u),
    Lp.coeFn_smul c.im (reBack u)] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h2, h3, smul_eq_mul, smul_eq_mul]
  have h4' : (c • u) (1 / x) = c * u (1 / x) := h4
  rw [h4', Complex.mul_im]

/-- 두 되돌림은 `H_*` 의 이음매 공간 `W_K` 를 제3장의 `W_K` 로 보낸다. -/
theorem reBack_imBack_mem_W {K : ℕ} {u : Hstar} (hu : u ∈ W K) :
    reBack u ∈ Gear.PD.Ch2.HexaReduction.W K ∧ imBack u ∈ Gear.PD.Ch2.HexaReduction.W K := by
  rw [W] at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨d, hd, rfl⟩ := hv
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_coe.1 hd)
    rw [← hexaToHstar_γL hd0, reBack_hexaToHstar, imBack_hexaToHstar]
    exact ⟨Submodule.subset_span ⟨d, hd, rfl⟩, Submodule.zero_mem _⟩
  | zero =>
    rw [map_zero, map_zero]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  | smul c x _ hx =>
    rw [reBack_smul, imBack_smul]
    exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hx.1) (Submodule.smul_mem _ _ hx.2),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hx.2) (Submodule.smul_mem _ _ hx.1)⟩

/-- 제3장의 거리열은 `H_*` 의 거리열 `d_K` 를 넘지 않는다. -/
theorem hexa_infDist_le_dK (K : ℕ) :
    Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) ≤ dK K := by
  apply le_ciInf
  intro u
  have hR := (reBack_imBack_mem_W u.2).1
  calc Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν))
      ≤ dist Gear.PD.Ch2.HexaReduction.χL (reBack u) := Metric.infDist_le_dist_of_mem hR
    _ = ‖reBack (hLp - u)‖ := by
        rw [dist_eq_norm, map_sub, ← hexaToHstar_χL, reBack_hexaToHstar]
    _ ≤ ‖hLp - u‖ := norm_reBack_le _

/-- **두 거리열의 일치.** `H_*` 의 거리열 `d_K` 는 제3장의 거리열 `infDist(χ, W_K)` 와 같다. -/
theorem dK_eq_hexa_infDist (K : ℕ) :
    dK K = Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) :=
  le_antisymm (dK_le_hexa_infDist K) (hexa_infDist_le_dK K)

/-- 제3장의 `W_K` 는 `span {ρ_a : a 제곱인수 없음}` 안에 있다. -/
theorem hexaW_le_span (K : ℕ) :
    Gear.PD.Ch2.HexaReduction.W K ≤ Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a : ℕ | Squarefree a}) := by
  rw [Gear.PD.Ch2.HexaReduction.W, Submodule.span_le]
  rintro _ ⟨d, hd, rfl⟩
  have hdvd : d ∣ primorialFirst K := Nat.dvd_of_mem_divisors (Finset.mem_coe.1 hd)
  have hsq : Squarefree d := (squarefree_primorialFirst K).squarefree_of_dvd hdvd
  rw [SetLike.mem_coe, Gear.PD.Ch2.HexaReduction.γL_eq]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨d, hsq, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, squarefree_one, rfl⟩))

/-- 폐포 입력 `h₁` 은 `d_K → 0` 과 동치이다. -/
theorem h1_iff_tendsto_dK :
    Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a : ℕ | Squarefree a}) :
      Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) ↔ Tendsto dK atTop (𝓝 0) := by
  constructor
  · intro h
    exact (rh_hexa_reduction h).2.2.1
  · intro h
    have hfun : dK = fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL
        (Gear.PD.Ch2.HexaReduction.W K : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) := funext dK_eq_hexa_infDist
    rw [hfun] at h
    have hcl := (tendsto_infDist_zero_iff_mem_closure_iUnion
      (s := fun K => (Gear.PD.Ch2.HexaReduction.W K : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)))
      (fun K L hKL => Gear.PD.Ch2.HexaReduction.W_mono hKL) (fun K => ⟨0, Submodule.zero_mem _⟩)
      Gear.PD.Ch2.HexaReduction.χL).1 h
    refine closure_mono ?_ hcl
    intro v hv
    obtain ⟨K, hK⟩ := mem_iUnion.1 hv
    exact hexaW_le_span K hK

/-- 폐포 입력 `h₁` 은 이음매 잔차의 소멸 `r_h = 0` 과 동치이다. -/
theorem h1_iff_seamResidueH :
    Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a : ℕ | Squarefree a}) :
      Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) ↔ seamResidueH = 0 :=
  h1_iff_tendsto_dK.trans seamResidueH_eq_zero_iff_tendsto_dK.symm

/-- 폐포 입력 `h₁` 은 영기어 이음매 조건 (`remHom₁` 의 `X₀` 경유) 과 동치이다. -/
theorem h1_iff_zeroGearSeam :
    Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a : ℕ | Squarefree a}) :
      Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) ↔ ThroughZeroGear remHom₁ :=
  h1_iff_seamResidueH.trans (residueHom_through_iff _).symm

/-- 폐포 입력 `h₁` 은 `RiemannHypothesis` 와 동치이다. -/
theorem h1_iff_riemannHypothesis :
    Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a : ℕ | Squarefree a}) :
      Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) ↔ RiemannHypothesis :=
  h1_iff_seamResidueH.trans riemannHypothesis_iff_seamResidueH_eq_zero.symm

/-- **6중 동치.** 폐포 입력 `h₁`, `RiemannHypothesis`, `r_h = 0`, `h ∈ closedImage`, `d_K → 0`, 이음매 잔차
사상 `remHom₁` 의 `X₀` 경유는 서로 동치이다. -/
theorem h1_tfae :
    List.TFAE [Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ
        (Gear.PD.Ch2.HexaReduction.ρL '' {a : ℕ | Squarefree a}) : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)),
      RiemannHypothesis, seamResidueH = 0, hLp ∈ Gear.PD.Ch2.RH.Reduced.closedImage,
      Tendsto dK atTop (𝓝 0), ThroughZeroGear remHom₁] := by
  tfae_have 1 ↔ 2 := h1_iff_riemannHypothesis
  tfae_have 1 ↔ 3 := h1_iff_seamResidueH
  tfae_have 3 ↔ 4 := Gear.PD.Ch1.SeamCohomology.seamResidue_eq_zero_iff_mem _ _
  tfae_have 1 ↔ 5 := h1_iff_tendsto_dK
  tfae_have 1 ↔ 6 := h1_iff_zeroGearSeam
  tfae_finish

end SeamClosure

end HexaLink

/-! ## 8. 구체적 기어 모형과 영기어 이음매의 여섯 칸 -/

noncomputable section GearModel

open MeasureTheory Gear.PD.Ch2.RH
  Gear.PD.Ch2.RH.SeamResidue

/-! ### 8.1 모형 자료 -/

/-- **90° 기어 시프트** `z ↦ i z` (실선형 연산자). -/
def gearShift : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ

theorem gearShift_apply (z : ℂ) : gearShift z = Complex.I * z := by
  simp [gearShift]

/-- **기어 잔차** `t ↦ {t}`: `t = ⌊t⌋ + {t}` 의 나머지. -/
def gearResidue (t : ℝ) : ℝ := Int.fract t

/-- 내주는 슬롯 `1 - {t}`. -/
def gearSlot (t : ℝ) : ℝ := 1 - Int.fract t

/-- 기어 공간 `D = ℝ`. -/
def gearSpace : Submodule ℝ ℝ := ⊤

/-- 기어 공간의 반노름 `p(x) = |x|`. -/
def gearSeminorm : Seminorm ℝ gearSpace := (normSeminorm ℝ ℝ).comp gearSpace.subtype

/-- 기어 층 하나 `D₀ = ℝ`. -/
def gearLayer : Unit → Submodule ℝ ℝ := fun _ => ⊤

/-- 기어 층의 반노름 `p₀(y) = |y|`. -/
def gearLayerSeminorm : ∀ i, Seminorm ℝ (gearLayer i) :=
  fun i => (normSeminorm ℝ ℝ).comp (gearLayer i).subtype

/-- 층의 등거리 매장 `J₀ = id`. -/
def gearLayerEmbed : Unit → ℝ →ₗᵢ[ℝ] ℝ := fun _ => LinearIsometry.id

/-- 층으로의 절단 `P₀ = id`. -/
def gearLayerProj : ∀ i, gearSpace → gearLayer i := fun _ x => ⟨(x : ℝ), Submodule.mem_top⟩

/-- 감김수 좌표 `ℚ → ℚ^{pt}`. -/
def gearWinding : ℚ →ₗ[ℚ] Unit → ℚ := LinearMap.pi fun _ => LinearMap.id

/-- 감김수 생성원 `1`. -/
def gearGenerator : Unit → ℚ := fun _ => 1

/-- `L(s) = s² - 1`. -/
def gearL : ℂ → ℂ := fun s => s ^ 2 - 1

/-- `V(s) = s + 1`. -/
def gearV : ℂ → ℂ := fun s => s + 1

/-- `ZMod 2` 의 홀수 류 `{1}`. -/
def gearOdd : Set (ZMod 2) := {1}

/-- 늘 거절하는 판정기. -/
def gearDecider : ZMod 2 → Bool := fun _ => false

/-- 판정기의 모임 `𝔐 = {gearDecider}`. -/
def gearDeciders : Set (ZMod 2 → Bool) := {gearDecider}

/-- `𝐍𝐏 = {∅, {1}}`. -/
def gearNP : Set (Set (ZMod 2)) := {∅, gearOdd}

/-- 환원 `S₁ ≼ S₂ ⟺ S₁ = S₂ ∨ S₁ = ∅`. -/
def gearReduction : Set (ZMod 2) → Set (ZMod 2) → Prop := fun S₁ S₂ => S₁ = S₂ ∨ S₁ = ∅

/-- 늘 거절하는 판정기는 영기어 허브 `X₀ = ZMod 1` 을 지난다. -/
theorem gearDecider_factors_zeroGear :
    gearDecider = (fun _ : ZMod 1 => false) ∘ ZMod.castHom (one_dvd 2) (ZMod 1) := rfl

/-- 늘 거절하는 판정기의 판정 오차는 언어 자신이다. -/
theorem rem₆_gearDecider (S : Set (ZMod 2)) : Rem₆ S gearDecider = S := by
  ext x
  simp [Rem₆, gearDecider]

/-- `𝐏 = {∅}`. -/
theorem polyClass_gearDeciders : polyClass gearDeciders = {∅} := by
  ext S
  constructor
  · rintro ⟨M, hM, hR⟩
    rw [gearDeciders, Set.mem_singleton_iff] at hM
    subst hM
    rw [rem₆_gearDecider] at hR
    exact hR
  · intro hS
    rw [Set.mem_singleton_iff] at hS
    subst hS
    exact ⟨gearDecider, rfl, rem₆_gearDecider _⟩

/-- 기어 층의 변분 간극은 `1` 이다. -/
theorem gearLayer_gap (i : Unit) :
    variationalGap (gearLayer i) (gearLayerSeminorm i) = ((1 : ℝ) : EReal) := by
  have hne : Nonempty {x : gearLayer i // ‖(x : ℝ)‖ = 1} := ⟨⟨⟨1, Submodule.mem_top⟩, by simp⟩⟩
  have h : ∀ x : {x : gearLayer i // ‖(x : ℝ)‖ = 1},
      (((gearLayerSeminorm i x.1 ^ 2 : ℝ)) : EReal) = ((1 : ℝ) : EReal) := by
    intro x
    have hx := x.2
    simp [gearLayerSeminorm, hx]
  rw [variationalGap, iInf_congr h, iInf_const]

/-! ### 8.2 잔차계 -/

/-- **구체적 기어 모형.** 모형 자료가 잔차계 조건 (R2)–(R6) 을 만족한다. -/
theorem gearModel : RemainderSystem (F := fun _ : Unit => ℝ) (⊤ : WithTop ℝ) 0 gearResidue gearSlot
    gearResidue gearSpace gearSeminorm gearLayer gearLayerSeminorm gearLayerEmbed 1 gearWinding gearL gearV 1
    gearDeciders gearNP gearReduction gearOdd where
  enstrophy t _ _ := by simp [gearResidue, Int.fract_nonneg]
  continuation _ hτ := absurd hτ WithTop.top_ne_coe
  slotBalance t _ := ⟨by simp [gearSlot, (Int.fract_lt_one t).le], by simp [gearSlot, gearResidue]⟩
  embed _ _ := Submodule.mem_top
  energy _ _ := by simp [gearSeminorm, gearLayerSeminorm, gearLayerEmbed]
  layerGap := gearLayer_gap
  winding x y h := by
    have := congr_fun h ()
    simpa [gearWinding] using this
  analytic := ⟨by unfold gearL; fun_prop, by unfold gearV; fun_prop, one_ne_zero, by norm_num [gearV]⟩
  complete := by
    refine ⟨?_, ?_, Or.inr rfl, ?_⟩
    · rw [polyClass_gearDeciders]
      intro S hS
      rw [Set.mem_singleton_iff] at hS
      exact Or.inl hS
    · rintro S₁ S₂ (h | h) hS₂
      · exact h ▸ hS₂
      · rw [polyClass_gearDeciders, h]
        rfl
    · rintro S (h | h)
      · exact Or.inr h
      · exact Or.inl h

/-! ### 8.3 구조 조건 -/

/-- **구조 조건 1.** 90° 기어 시프트는 반대칭이다. -/
theorem gearModel_struct_1 (x y : ℂ) : inner ℝ (gearShift x) y = -inner ℝ x (gearShift y) := by
  simp [gearShift, Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

/-- **구조 조건 2.** 받는 슬롯 `{t}` 와 내주는 슬롯 `1 - {t}` 는 비음수이고 기어 잔차만큼 주고받는다. -/
theorem gearModel_struct_2 :
    (∀ t ≥ (0 : ℝ), gearResidue t = gearResidue 0 + gearResidue t) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ gearResidue t) ∧
      ∀ t : ℝ, 0 ≤ t → 0 ≤ gearSlot t ∧ gearSlot t = gearSlot 0 - gearResidue t :=
  ⟨fun _ _ => by simp [gearResidue], fun t _ => Int.fract_nonneg t, gearModel.slotBalance⟩

/-- **구조 조건 3.** 기어 층의 변분 간극은 `μ₀ = 1 > 0` 이다. -/
theorem gearModel_struct_3 :
    (0 : ℝ) < 1 ∧ ∀ i, variationalGap (gearLayer i) (gearLayerSeminorm i) = ((1 : ℝ) : EReal) :=
  ⟨one_pos, gearLayer_gap⟩

/-! ### 8.4 입력 `h₂`–`h₆` -/

/-- **`h₂`.** 기어 잔차는 `|{t}| ≤ 1` 이라 창 유계이다. -/
theorem gearModel_h2 : gearResidue ∈ windowBounded (⊤ : WithTop ℝ) := fun _ =>
  ⟨1, fun t _ _ _ => by
    rw [gearResidue, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le⟩

/-- **`h₃`.** 층이 공간 전체라 절단 잔차는 `0` 이다. -/
theorem gearModel_h3 (x : gearSpace) :
    Tendsto (Rem₃ gearSpace gearSeminorm gearLayer gearLayerEmbed gearModel.embed gearLayerProj x)
      (⊤ : Filter Unit) (𝓝 0) := by
  have h : Rem₃ gearSpace gearSeminorm gearLayer gearLayerEmbed gearModel.embed gearLayerProj x =
      fun _ => 0 := by
    funext i
    simp [Rem₃, gearLayerProj, gearLayerEmbed]
  rw [h]
  exact tendsto_const_nhds

/-- **`h₄`.** 감김수 생성원 `1` 이 `ℚ` 를 생성하므로 `Rem₄ = 0`. -/
theorem gearModel_h4 : Rem₄ gearWinding gearGenerator = 0 := by
  rw [(hodge_hexa_reduction gearModel.winding gearGenerator).2.1, Submodule.eq_top_iff']
  intro v
  have hv : v = v • (1 : ℚ) := by simp
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)

/-- **`h₅`.** `s² - 1 = (s - 1)(s + 1)` 이라 약분 잔차는 `1` 근처에서 `0` 이다. -/
theorem gearModel_h5 : Tendsto (Rem₅ gearL gearV 1 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ≠ -1 :=
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ -1))
  filter_upwards [hne, self_mem_nhdsWithin] with s hs hs1
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h2 : s + 1 ≠ 0 := by
    intro h
    apply hs
    linear_combination h
  simp only [Rem₅, gearL, gearV, pow_one]
  rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, div_self (mul_ne_zero h1 h2), sub_self]

/-- **`h₆`.** 늘 거절하는 판정기는 홀수 류의 점 `1` 에서 틀린다. -/
theorem gearModel_h6 : ∀ M ∈ gearDeciders, Rem₆ gearOdd M ≠ ∅ := by
  intro M hM
  rw [gearDeciders, Set.mem_singleton_iff] at hM
  subst hM
  rw [rem₆_gearDecider]
  exact Set.singleton_ne_empty _

/-! ### 8.5 여섯 칸의 종결 -/

open Classical in
/-- `millennium_hexa_reduction_complete` 의 2–6 칸을 모형 자료에 넣은 명제. -/
def GearModelFiveBlocks : Prop :=
  ((∀ (x y : ℂ) (θ : ℝ), y - x = θ • gearShift ((1 / 2 : ℝ) • (x + y)) → ‖y‖ = ‖x‖) ∧
      gearResidue ∈ windowBounded (⊤ : WithTop ℝ) ∧
      ThroughZeroGear (remHom₂ (⊤ : WithTop ℝ) gearResidue gearResidue) ∧ (⊤ : WithTop ℝ) = ⊤) ∧
    ((∀ (M : ℕ) [NeZero M], 2 ≤ M → 1 % M ≠ 0 ∧ ∑ k : Fin M, Omega.carry k 1 = 1) ∧
      Gear.PD.Ch2.HexaReduction.varGap gearSpace gearSeminorm = 1 ∧
      variationalGap gearSpace gearSeminorm = ((1 : ℝ) : EReal) ∧
      ThroughZeroGear (remHom₃ gearSpace gearSeminorm gearLayer gearLayerEmbed gearModel.embed
        gearLayerProj ⊤)) ∧
    (Submodule.span ℚ (Set.range gearGenerator) = ⊤ ∧
      ThroughZeroGear (remHom₄ gearWinding gearGenerator)) ∧
    (analyticOrderAt gearL 1 = ((1 : ℕ) : ℕ∞) ∧
      (∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧ U 1 = 1 * gearV 1 ∧ ∀ s, gearL s = (s - 1) ^ 1 * U s) ∧
      ThroughZeroGear (remHom₅ gearL gearV 1 1)) ∧
    ((∀ M ∈ gearDeciders, ¬ThroughZeroGear (remHom₆ gearOdd M) ∧ ∃ x, AddMonoidHom.mulRight
        ((if M x = true then (1 : ℤ) else 0) - if x ∈ gearOdd then 1 else 0) ≠ 0) ∧
      polyClass gearDeciders ≠ gearNP)

open Classical in
/-- **다섯 칸의 무전제 결론.** 구조 조건 세 개와 입력 `h₂`–`h₆` 을 6절의 연결 정리 (`ns_hexa_reduction`,
`ym_hexa_reduction`, `hodge_hexa_reduction`, `bsd_hexa_reduction`, `pnp_hexa_reduction`) 에 넣어, 통합 정리의
2–6 칸을 모형 자료에서 전제 없이 얻는다. 결론은 모형 자료에 대한 진술이다. -/
theorem gear_model_five_blocks : GearModelFiveBlocks := by
  unfold GearModelFiveBlocks
  have hflush := millennium_zero_gear_hub_flush gearModel gearLayerProj (⊤ : Filter Unit) gearGenerator 1
  obtain ⟨hL, hV, hc, hV1⟩ := gearModel.analytic
  obtain ⟨hcons, -, hgear, hhub₂, htop⟩ := ns_hexa_reduction gearShift gearModel_struct_1
    gearModel.enstrophy gearModel.continuation gearModel.slotBalance gearModel_struct_2.1
    gearModel_struct_2.2.1 gearModel_h2
  obtain ⟨hcarry, hgapR, hhub₃⟩ := ym_hexa_reduction gearModel.embed gearModel.energy
    gearModel_struct_3.1 gearModel.layerGap gearLayerProj ⊤ gearModel_h3
  obtain ⟨-, h4, hhub₄⟩ := hodge_hexa_reduction gearModel.winding gearGenerator
  obtain ⟨U, hU, hU1, hfac, hord, hhub₅⟩ := bsd_hexa_reduction hL hV hc hV1 gearModel_h5
  have h6 : ∀ M ∈ gearDeciders, ¬ThroughZeroGear (remHom₆ gearOdd M) ∧ ∃ x, AddMonoidHom.mulRight
      ((if M x = true then (1 : ℤ) else 0) - if x ∈ gearOdd then 1 else 0) ≠ 0 := fun M hM =>
    ⟨(pnp_hexa_reduction gearOdd M).1.2 (gearModel_h6 M hM),
      (pnp_hexa_reduction gearOdd M).2.1 (gearModel_h6 M hM)⟩
  exact ⟨⟨hcons, hgear, hhub₂, htop⟩,
    ⟨fun M _ hM => (hcarry M hM).2, hgapR, hflush.2.2.1 hhub₃, hhub₃⟩,
    ⟨h4.1 gearModel_h4, hhub₄.2 (h4.1 gearModel_h4)⟩,
    ⟨hord, ⟨U, hU, hU1, hfac⟩, hhub₅⟩,
    ⟨h6, (hflush.2.2.2.2.2.2).2 fun M hM => (h6 M hM).1⟩⟩

open Classical in
/-- **`h₁` 하나만 남긴 통합.** `millennium_hexa_reduction_complete` 를 시그니처 그대로 부르고, 구조 조건 세 개
(`gearModel_struct_1`–`gearModel_struct_3`) 와 입력 `gearModel_h2`–`gearModel_h6` 을 대입한다. 첫 칸은 `h₁` 에서
오는 리만 가설 쪽 결론이고, 나머지는 `GearModelFiveBlocks` 이다. `h₁` 은 모형 자료와 무관하고
`RiemannHypothesis` 와 동치이다 (`h1_iff_riemannHypothesis`). -/
theorem gear_model_hexa_of_h1
    (h₁ : Gear.PD.Ch2.HexaReduction.χL ∈ closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a | Squarefree a}) :
      Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν))) :
    (RiemannHypothesis ∧ ThroughZeroGear remHom₁ ∧ Tendsto dK atTop (𝓝 0) ∧
      Tendsto (fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set _)) atTop (𝓝 0)) ∧
    GearModelFiveBlocks :=
  millennium_hexa_reduction_complete gearModel gearLayerProj ⊤ gearGenerator 1 gearShift gearModel_struct_1
    gearModel_struct_2.1 gearModel_struct_2.2.1 gearModel_struct_3.1 h₁ gearModel_h2 gearModel_h3 gearModel_h4
    gearModel_h5 gearModel_h6

open Classical in
/-- **영기어 이음매 조건 하나에서 여섯 칸.** 이음매 잔차 사상 `remHom₁` 이 영기어 `X₀` 를 경유하면
(`h1_iff_zeroGearSeam` 으로 `h₁` 과 동치) 구체적 기어 모형의 여섯 칸이 모두 성립한다. -/
theorem gear_model_hexa_of_zeroGearSeam (h : ThroughZeroGear remHom₁) :
    (RiemannHypothesis ∧ ThroughZeroGear remHom₁ ∧ Tendsto dK atTop (𝓝 0) ∧
      Tendsto (fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set _)) atTop (𝓝 0)) ∧
    GearModelFiveBlocks :=
  gear_model_hexa_of_h1 (h1_iff_zeroGearSeam.2 h)

open Classical in
/-- **여섯 칸의 완전 판정.** 구체적 기어 모형의 여섯 칸은 영기어 이음매 조건 `ThroughZeroGear remHom₁` 과
동치이다. 그 조건은 `h1_tfae` 로 폐포 입력 `h₁`, `RiemannHypothesis`, `r_h = 0`, `d_K → 0` 과 동치이다. -/
theorem gear_model_hexa_iff_zeroGearSeam :
    ((RiemannHypothesis ∧ ThroughZeroGear remHom₁ ∧ Tendsto dK atTop (𝓝 0) ∧
      Tendsto (fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL (Gear.PD.Ch2.HexaReduction.W K : Set _)) atTop (𝓝 0)) ∧
      GearModelFiveBlocks) ↔ ThroughZeroGear remHom₁ :=
  ⟨fun h => h.1.2.1, gear_model_hexa_of_zeroGearSeam⟩

end GearModel

end Gear.PD.HexaBridge
