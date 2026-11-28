import Lib.GaloisRep.Pseudocharacter.FibreSum
import Lib.PadicHodge.Limit.LocalLimit

/-! Part of: Characters with finite image on inertia are potentially crystalline of weight 0 (known
result; see Lib.PadicHodge.Characters.LocalCharacters).

Set-up used by: Characters with finite image on inertia are potentially crystalline of weight 0.

This file: Algebra lemma: killing polynomials in all positive degrees give one in degree zero.
Finite type, weights, killing polynomials pass to retracts and along open embeddings. Twisting by a
character keeps goodness, shifts weights, rescales killing polynomials. Potentially unramified
characters are potentially crystalline, with jumps and Frobenius; Lang for GL_1. -/
seal Finset.univ Finset.sum Finset.prod

open Polynomial Finset Ideal Quotient PiTensorProduct Matrix Topology Multiset

open Filter Function Algebra TensorProduct Module Multiplicative IsScalarTower Subgroup LinearMap
  IsAdicComplete PadicComplex
variable {p} [ThePrime p] {Γ T} [Group Γ] [TopologicalSpace Γ] [CommRing T] [Algebra ℤ_[p] T]
  [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

attribute [local simp] smul_tmul' Finset.smul_sum pow_mul frobEnd smul_sub

attribute [local simp ←] tmul_sub mul_assoc

noncomputable instance : MulSemiringAction FrobGal (Ainf ⊗[ℤ_[p]] T) :=
  ⟨by simp [TensorProduct.one_def],
  fun m ↦ (Algebra.TensorProduct.map (MulSemiringAction.toAlgHom ℤ_[p] _ m) (.id _ T)).map_mul⟩
