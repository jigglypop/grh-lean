import Lib.LocalGL.Iwahori.HeckeCounts

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Local matching of pro-p Iwahori double cosets of t and its norm. Sums over columns of a
parahoric, counting vectors by last non-zero coordinate. -/
seal Finset.univ Finset.sum Finset.prod

open DoubleCoset Finset Fint Function IsLocalRing Matrix Polynomial Valued WithZero

attribute [-simp] RingHom.coe_pow

variable {F N} [Field F] [Valued F ℤᵐ⁰] {σ : F →+* F} (hv : ∀ x, v (σ x) = v x)

include hv

lemma map_mem_proIwahori_iff_of_isometry {g : GL (Fin N) F} : g.map σ ∈ proIwahori ↔
  g ∈ proIwahori := map_mem_proIwahori_iff_of_isEquiv (.of_eq (by bound))

lemma v_ringHom_pow_apply i x : v ((σ ^ i) x) = v x := i.rec rfl (by simp_all [pow_succ'])

attribute [local simp] charpoly_diagonal map_smul' Matrix.sum_apply twistedNorm_mem
  twistedNorm_succ' eval_prod diagGL_mem_proIwahori map_mem_proIwahori_iff_of_isometry mul_assoc
  mul_mem_cancel_left pow_succ' v_ringHom_pow_apply

variable {N : ℕ} {m : Fin N} {p : ℕ} {F'} [Field F'] [Valued F' ℤᵐ⁰] [CompactSpace 𝒪[F']]

attribute [-simp] residue_eq_zero_iff ZeroMemClass.coe_eq_zero

attribute [local simp] updateCol_apply PEquiv.mul_toMatrix_toPEquiv Subgroup.inclusion

omit hv

variable [CompactSpace 𝒪[F]]
