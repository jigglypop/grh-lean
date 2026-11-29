import Lib.GaloisRep.BaseChange.ParahoricColumns

/-! Part of: Deformed trace at one auxiliary level bounds the denominator (see
New.Patching.OnePrimeTie).

This file: Transfer to finite GL_n of a line-stabiliser character factors through the determinant.
First-order deformation of the trace at one prime via logarithm and transfer, abstract ring form. -/

open Nat Valued Finset IsLocalRing Units Matrix Pi GeneralLinearGroup SpecialLinearGroup

open Subgroup IsComplement MulAction leftTransversals ZMod

attribute [-simp] zsmul_eq_mul zsmul_one

variable {Γ R} [Group Γ] [Fintype Γ] [Ring R] {m} [NeZero m] (ρ : Γ →* R) {H : Subgroup Γ}
  (c : Γ →* Multiplicative (ZMod m)) {S} [Ring S] (σ : R →+* S) (hm : (m : S) = 0)

include hm

