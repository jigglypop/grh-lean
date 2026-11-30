-- HARNESS_TYPE: TYPE_1

import Gear.PD.Ch1_GearScheme
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# 제1장: 이음매 코호몰로지와 일반점 줄기 동형

표수 0 인 체 `K` 위의 가군 `V`, 부분가군 `B`, 원소 `h ∈ V` 에 대해 축약 코호몰로지 `H̄ = V ⧸ B` 와 류 `[h]` 를
두고, 모노이드 기어 스킴 `MSpec(ℕ)` 의 일반점 `η = (0)` 에서의 줄기 `H̄_η` (0 이 아닌 정수 전체에서의 국소화) 와
`H̄` 사이의 가군 동형을 세운다. 이름공간은 `Gear.PD.Ch1.SeamCohomology` 이다.

* `ReducedH B = V ⧸ B`, `cls B h = [h]`, `cls_eq_zero_iff`: `[h] = 0 ↔ h ∈ B`.
* `isLocalizedModule_id`: 0 이 아닌 정수는 `H̄` 위에서 가역이므로 항등 사상 `H̄ → H̄` 는 0 이 아닌 정수 전체에서의
  국소화이다.
* `genericStalkEquiv B : H̄ ≃ₗ[ℤ] H̄_η`, `genericStalkEquiv_apply`: 이 동형은 국소화 사상 `x ↦ x / 1` 이다.
* `seamResidue B h = [h] / 1 ∈ H̄_η` (이음매 잔차), `reducedSeam B`: `MSpec(ℕ)` 위의 그로텐디크 기어 이음매로서
  일반점이 `(0)` 이고 국소화가 `H̄ → H̄_η` 인 것. `reducedSeam_loc_cls`: 그 국소화가 `[h]` 를 이음매 잔차로 보낸다.
* `cls_eq_zero_of_seamResidue_eq_zero`: 이음매 잔차가 0 이면 `Φ = (genericStalkEquiv B).symm` 의 영원 보존
  (`map_zero`) 으로 `[h] = Φ (seamResidue B h) = Φ 0 = 0`.
* `seamResidue_eq_zero_iff`, `seamResidue_eq_zero_iff_mem`: `seamResidue B h = 0 ↔ [h] = 0 ↔ h ∈ B`.
-/

noncomputable section

namespace Gear.PD.Ch1.SeamCohomology

open Gear.PD.Ch1.Scheme Set

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-! ## 축약 코호몰로지와 류 -/

/-- 축약 코호몰로지 `H̄ = V ⧸ B`. -/
abbrev ReducedH (B : Submodule K V) : Type _ := V ⧸ B

/-- `h ∈ V` 의 류 `[h] ∈ H̄`. -/
def cls (B : Submodule K V) (h : V) : ReducedH B := B.mkQ h

theorem cls_eq_zero_iff (B : Submodule K V) (h : V) : cls B h = 0 ↔ h ∈ B :=
  Submodule.Quotient.mk_eq_zero B

/-! ## 이음매 잔차 -/

/-- **이음매 잔차** `[h] / 1 ∈ H̄_η`: `[h]` 의 일반점 줄기 상. -/
def seamResidue (B : Submodule K V) (h : V) : LocalizedModule (nonZeroDivisors ℤ) (ReducedH B) :=
  LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) (ReducedH B) (cls B h)

/-- `MSpec(ℕ)` 위의 그로텐디크 기어 이음매: 두 차트는 공간 전체, 일반점은 `(0)`, 경계 연산자는 `x ↦ x` 와
`x ↦ -x`, 국소화는 일반점 줄기로 가는 사상 `H̄ → H̄_η` 이다. -/
def reducedSeam (B : Submodule K V) :
    GearSeam (MPrime ℕ) ℤ (ReducedH B) (ReducedH B)
      (LocalizedModule (nonZeroDivisors ℤ) (ReducedH B)) where
  U₀ := univ
  Uinf := univ
  isOpen_U₀ := isOpen_univ
  isOpen_Uinf := isOpen_univ
  cover := union_self univ
  η := zeroPrime
  generic := isGenericPoint_zeroPrime
  mem_inter := ⟨mem_univ _, mem_univ _⟩
  bdyMinus := LinearMap.id
  bdyPlus := -LinearMap.id
  loc := (LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) (ReducedH B)).toAddMonoidHom.toIntLinearMap
  cancel := fun x => by simp

theorem reducedSeam_eta (B : Submodule K V) : (reducedSeam B).η = zeroPrime := rfl

/-- 이음매의 국소화는 `[h]` 를 이음매 잔차로 보낸다. -/
theorem reducedSeam_loc_cls (B : Submodule K V) (h : V) :
    (reducedSeam B).loc (cls B h) = seamResidue B h := rfl

/-! ## 일반점 줄기 동형 -/

variable [CharZero K]


/-- 0 이 아닌 정수 `s` 는 `H̄` 위에서 가역이다: `s • x = (s : K) • x` 이고 `(s : K) ≠ 0` 이다. 그래서 항등 사상
`H̄ → H̄` 는 0 이 아닌 정수 전체에서의 국소화이다. -/
theorem isLocalizedModule_id (B : Submodule K V) :
    IsLocalizedModule (nonZeroDivisors ℤ) (LinearMap.id : ReducedH B →ₗ[ℤ] ReducedH B) where
  map_units s := by
    have hs : ((s : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero s)
    rw [Module.End.isUnit_iff]
    constructor
    · intro x y hxy
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K] at hxy
      have h2 := congrArg (fun z => ((s : ℤ) : K)⁻¹ • z) hxy
      simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using h2
    · intro y
      refine ⟨((s : ℤ) : K)⁻¹ • y, ?_⟩
      rw [Module.algebraMap_end_apply, ← Int.cast_smul_eq_zsmul K, smul_smul, mul_inv_cancel₀ hs,
        one_smul]
  surj y := ⟨(y, 1), one_smul _ _⟩
  exists_of_eq h := ⟨1, congr_arg _ h⟩

/-- **일반점 줄기 동형** `H̄ ≃ₗ[ℤ] H̄_η`. -/
def genericStalkEquiv (B : Submodule K V) :
    ReducedH B ≃ₗ[ℤ] LocalizedModule (nonZeroDivisors ℤ) (ReducedH B) :=
  haveI := isLocalizedModule_id B
  let e := IsLocalizedModule.iso (nonZeroDivisors ℤ) (LinearMap.id : ReducedH B →ₗ[ℤ] ReducedH B)
  AddEquiv.toIntLinearEquiv
    { toFun := e.symm
      invFun := e
      left_inv := e.apply_symm_apply
      right_inv := e.symm_apply_apply
      map_add' := e.symm.map_add }

/-- 일반점 줄기 동형은 국소화 사상 `x ↦ x / 1` 이다. -/
theorem genericStalkEquiv_apply (B : Submodule K V) (x : ReducedH B) :
    genericStalkEquiv B x = LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) (ReducedH B) x := by
  have := isLocalizedModule_id B
  exact IsLocalizedModule.iso_symm_apply (nonZeroDivisors ℤ) LinearMap.id x

theorem seamResidue_eq_genericStalkEquiv (B : Submodule K V) (h : V) :
    seamResidue B h = genericStalkEquiv B (cls B h) :=
  (genericStalkEquiv_apply B (cls B h)).symm

theorem genericStalkEquiv_symm_seamResidue (B : Submodule K V) (h : V) :
    (genericStalkEquiv B).symm (seamResidue B h) = cls B h := by
  rw [seamResidue_eq_genericStalkEquiv, LinearEquiv.symm_apply_apply]

/-- **이음매 잔차의 소멸에서 류의 소멸.** `seamResidue B h = 0` 이면
`[h] = Φ (seamResidue B h) = Φ 0 = 0` (`Φ = (genericStalkEquiv B).symm`, `map_zero`). -/
theorem cls_eq_zero_of_seamResidue_eq_zero {B : Submodule K V} {h : V}
    (hr : seamResidue B h = 0) : cls B h = 0 := by
  rw [← genericStalkEquiv_symm_seamResidue, hr, map_zero]

theorem seamResidue_eq_zero_of_cls_eq_zero {B : Submodule K V} {h : V}
    (hc : cls B h = 0) : seamResidue B h = 0 := by
  rw [seamResidue_eq_genericStalkEquiv, hc, map_zero]

/-- 이음매 잔차의 소멸과 류의 소멸은 동치이다. -/
theorem seamResidue_eq_zero_iff (B : Submodule K V) (h : V) :
    seamResidue B h = 0 ↔ cls B h = 0 :=
  ⟨cls_eq_zero_of_seamResidue_eq_zero, seamResidue_eq_zero_of_cls_eq_zero⟩

/-- 이음매 잔차의 소멸과 `h ∈ B` 는 동치이다. -/
theorem seamResidue_eq_zero_iff_mem (B : Submodule K V) (h : V) :
    seamResidue B h = 0 ↔ h ∈ B :=
  (seamResidue_eq_zero_iff B h).trans (cls_eq_zero_iff B h)

end Gear.PD.Ch1.SeamCohomology

/-! ## 쓰인 공리 -/

