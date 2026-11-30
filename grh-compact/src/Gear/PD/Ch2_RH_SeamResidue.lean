-- HARNESS_TYPE: TYPE_2

import Gear.PD.Ch1_SeamCohomology
import Gear.PD.Ch2_RH_ReducedCohomology
import Gear.PD.Ch2_RH_BaezDuarte
import Gear.PD.Ch2_RH_CriticalApprox

/-!
# 제2장: `H_*` 의 이음매 잔차와 축약 코호몰로지 류 `[h]`

제1장의 이음매 코호몰로지 (`Ch1_SeamCohomology`) 를 `K = ℂ`, `V = H_*`, `B = closedImage`
(`closure (span {γ_d : d 제곱인수 없음})`), `h = 𝟙(r > 1)` 에 넣는다. 이름공간은
`Gear.PD.Ch2.RH.SeamResidue` 이다. `r_h = seamResidueH = [h] / 1 ∈ H̄_η` 는 `H_*` 의 이음매 잔차이다.

* `cls_eq`: 제1장의 류 `[hLp]` 는 `Ch2_RH_ReducedCohomology` 의 `cls` 이다.
* `genericStalk_cls_eq_zero_iff`: 일반점 `η = (0)` 의 줄기에서 `[h]` 의 상이 0 인 것과 `[h] = 0` 은 동치이다
  (제1장 축약 코호몰로지 류의 소멸과 제6편 일반점 줄기 소멸의 접합).
* `cls_eq_zero_of_seamResidueH_eq_zero`: `r_h = 0` 이면 일반점 줄기 동형의 영원 보존으로 `[h] = 0`.
* `seamResidueH_eq_zero_iff_tendsto_dK`: `r_h = 0 ↔ Tendsto dK atTop (𝓝 0)`.
* `seamResidueH_eq_zero_iff_orthogonal`: `r_h = 0 ↔` 「제곱인수 없는 모든 `d` 에서 `γ_d` 에 수직인 `g` 는 `h` 에도
  수직이다」.
* `riemannHypothesis_of_seamResidueH_eq_zero`: `r_h = 0 → RiemannHypothesis`.
* `seamResidueH_ne_zero_of_zero`: `ζ(ρ) = 0`, `1/2 < Re ρ < 1` 이면 `r_h ≠ 0`.
* `seamResidueH_eq_zero_iff_criticalLineZetaApprox`: `r_h = 0 ↔ CriticalLineZetaApprox` (`Ch2_RH_BaezDuarte` 의
  임계선 위의 `ζ` 근사 명제).
* `baezDuarteNecessity_iff_seamResidueH`: `BaezDuarteNecessity ↔ (RiemannHypothesis → r_h = 0)`.
* `riemannHypothesis_iff_seamResidueH_eq_zero`: `RiemannHypothesis ↔ r_h = 0`
  (`Ch2_RH_CriticalApprox.criticalLineZetaApprox_of_rh` 로 필요 방향을 닫은 동치).
* `seamResidue_tfae` (**범용 잔차 소거기의 동치**): 다음 다섯 진술은 서로 동치이다.
  `RiemannHypothesis`, 이음매 잔차의 소멸 `r_h = 0`, 축약 코호몰로지 류의 소멸 `[h] = 0`,
  임계선 `L²` 근사 오차의 소멸 `CriticalLineZetaApprox` (`Σ = id_{G₀}`), `Tendsto dK atTop (𝓝 0)`.
  곧 `[h] = 0 ⟺ Σ = id_{G₀}` 이고, 둘은 각각 `RiemannHypothesis` 와 동치이다.
-/

section

namespace Gear.PD.Ch2.RH.SeamResidue

open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.Reduced Gear.PD.Ch2.RH.BaezDuarte Filter Topology
open Gear.PD.Ch2.RH.CriticalApprox

/-- `H_*` 의 이음매 잔차 `r_h = [h] / 1 ∈ H̄_η`. -/
noncomputable abbrev seamResidueH : LocalizedModule (nonZeroDivisors ℤ) ReducedH1 :=
  Ch1.SeamCohomology.seamResidue closedImage hLp

theorem cls_eq : Ch1.SeamCohomology.cls closedImage hLp = cls := rfl

theorem seamResidueH_eq_zero_iff_cls : seamResidueH = 0 ↔ cls = 0 :=
  Ch1.SeamCohomology.seamResidue_eq_zero_iff closedImage hLp

/-- 일반점 줄기에서 `[h]` 의 상이 0 인 것과 `[h] = 0` 은 동치이다. -/
theorem genericStalk_cls_eq_zero_iff :
    LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) ReducedH1 cls = 0 ↔ cls = 0 :=
  seamResidueH_eq_zero_iff_cls

/-- `r_h = 0` 이면 `[h] = Φ r_h = Φ 0 = 0` (`Φ` 는 제1장의 일반점 줄기 동형의 역). -/
theorem cls_eq_zero_of_seamResidueH_eq_zero (h : seamResidueH = 0) : cls = 0 :=
  Ch1.SeamCohomology.cls_eq_zero_of_seamResidue_eq_zero h

theorem seamResidueH_eq_zero_iff_tendsto_dK : seamResidueH = 0 ↔ Tendsto dK atTop (𝓝 0) :=
  seamResidueH_eq_zero_iff_cls.trans cls_eq_zero_iff_tendsto_dK

theorem seamResidueH_eq_zero_iff_orthogonal :
    seamResidueH = 0 ↔
      ∀ g : Hstar, (∀ d : ℕ, Squarefree d → inner ℂ (gammaLp d) g = 0) → inner ℂ hLp g = 0 :=
  seamResidueH_eq_zero_iff_cls.trans cls_eq_zero_iff_orthogonal

theorem riemannHypothesis_of_seamResidueH_eq_zero (h : seamResidueH = 0) : RiemannHypothesis :=
  riemannHypothesis_of_cls_eq_zero (seamResidueH_eq_zero_iff_cls.mp h)

theorem seamResidueH_ne_zero_of_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) : seamResidueH ≠ 0 :=
  fun h => cls_ne_zero_of_zero hζ hρ h1 (seamResidueH_eq_zero_iff_cls.mp h)

theorem baezDuarteNecessity_iff_seamResidueH :
    BaezDuarteNecessity ↔ (RiemannHypothesis → seamResidueH = 0) := by
  rw [baezDuarteNecessity_iff_cls, seamResidueH_eq_zero_iff_cls]

/-- 이음매 잔차의 소멸과 임계선 위의 `ζ` 근사 명제는 동치이다. -/
theorem seamResidueH_eq_zero_iff_criticalLineZetaApprox :
    seamResidueH = 0 ↔ CriticalLineZetaApprox :=
  seamResidueH_eq_zero_iff_tendsto_dK.trans criticalLineZetaApprox_iff_tendsto_dK.symm

/-- **`RiemannHypothesis ↔ r_h = 0`.** 필요 방향은 `criticalLineZetaApprox_of_rh` 이다. -/
theorem riemannHypothesis_iff_seamResidueH_eq_zero : RiemannHypothesis ↔ seamResidueH = 0 :=
  ⟨fun hRH => seamResidueH_eq_zero_iff_criticalLineZetaApprox.mpr
      (criticalLineZetaApprox_of_rh hRH),
    riemannHypothesis_of_seamResidueH_eq_zero⟩

/-- **범용 잔차 소거기의 동치.** `RiemannHypothesis`, `r_h = 0`, `[h] = 0`,
`CriticalLineZetaApprox` (임계선 `L²` 근사 오차의 소멸, `Σ = id_{G₀}`), `Tendsto dK atTop (𝓝 0)` 은
서로 동치이다. -/
theorem seamResidue_tfae :
    List.TFAE [RiemannHypothesis, seamResidueH = 0, cls = 0, CriticalLineZetaApprox,
      Tendsto dK atTop (𝓝 0)] := by
  tfae_have 1 ↔ 2 := riemannHypothesis_iff_seamResidueH_eq_zero
  tfae_have 2 ↔ 3 := seamResidueH_eq_zero_iff_cls
  tfae_have 2 ↔ 4 := seamResidueH_eq_zero_iff_criticalLineZetaApprox
  tfae_have 2 ↔ 5 := seamResidueH_eq_zero_iff_tendsto_dK
  tfae_finish

end Gear.PD.Ch2.RH.SeamResidue

/-! ## 쓰인 공리 -/

