import Lib.GLn.Dual.MixedCartan
import Lib.General.LinearAlgebra.BlockMatrices

/-! Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
see Lib.GLn.Branching.Branching).

Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Tensors on complementary blocks lie in the Cartan component; integral, isometric,
equivariant product. Linearity, Fubini and integrality of class sums weighted by automorphism
groups. -/

open HasFiniteType Fintype PolyRep Kronecker Matrix Sum

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [Fintype n] [Fintype N] [Fintype m]
  {kp km : Φ → _} [NormedField L] [IsUltrametricDist L] (ε : N ⊕ m ≃ n)

/-- The condition that |N| ≤ |n| and that the column multiplicities kp(τ, h) vanish for all τ
and all heights h with |N| ≤ h < |n|. -/
abbrev HasColumnsBelow n N [Fintype n] [Fintype N] (kp : Φ → _) := FitsRanks N n kp ∧
  schurDetExp N n kp = 0

/-- The bilinear product of vectors of weights kp, km: tensor their Schur images under the
N-columns of g and the m-columns of g⁻ᵀ, then apply an integral left inverse of `mixedCartan`. -/
noncomputable def cartanProduct (g : Φ → GL n R) :=
  ((vecMulVecBilin ..).compl₁₂ (schur kp (g · |>.1.submatrix
  id (ε ∘ inl))).mulVecLin (schur km fun τ ↦ (g τ)⁻¹.1ᵀ.submatrix id (ε ∘ inr)).mulVecLin).compr₂
  (((mixedCartan ..).2.choose.map (↑)).mulVecLin ∘ₗ .pi fun p ↦ entryLinearMap _ _ p.1 p.2)

variable (hN : HasColumnsBelow n N kp) (hm : HasColumnsBelow n m km) (ε :
  N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K]

include hN hm

attribute [local simp] Finset.smul_sum classSum smul_smul

variable {G G' W W'} [Group G] [Group G'] {Γ} {K : Subgroup G} {Γ' K'} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] [TopologicalSpace G] [TopologicalSpace G'] [@HasFiniteType G _ Γ K
  _] [@HasFiniteType G' _ Γ' K' _] {A} [Ring A] [Algebra ℚ A] (a : A) (f : G → A)

omit hN hm

lemma map_classSum {F} [FunLike F W _] [AddMonoidHomClass F W W'] (L : F) f :
    L (classSum Γ K f) = classSum Γ K (L <| f ·) := by simp [map_rat_smul]

lemma mul_classSum : a * classSum Γ K f = classSum Γ K (a * f ·) := by simp [Finset.mul_sum]

@[simp] lemma classSum_mul : classSum Γ K f * a = classSum Γ K (f · * a) := by simp [Finset.sum_mul]

lemma smul_classSum_mem {S} [SetLike S W] [AddSubmonoidClass S W] (p : S) {M} (hM : ∀ g, Nat.card
    (classAut Γ K g) ∣ M) {f} (hf : ∀ g, f g ∈ p) : M • classSum Γ K f ∈ p := by simp_all [
  ← smul_assoc, ← division_def, ← Nat.cast_div_charZero, Nat.cast_smul_eq_nsmul, sum_mem, nsmul_mem]

