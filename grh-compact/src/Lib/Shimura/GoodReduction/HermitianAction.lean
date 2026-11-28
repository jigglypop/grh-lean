import Lib.Shimura.GoodReduction.ThetaOrthogonality
import Lib.Shimura.AbelianScheme.ThetaFamily

/-! Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Polarised torus with multiplications: canonical multiplier, normalised translations,
isogeny kernels and degree. -/

noncomputable section

open Complex ComplexConjugate QuotientAddGroup LinearMap LinearEquiv NeZero Algebra.IsAlgebraic


variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] (L : Submodule ℤ V) (B :
  LatticeForm L) (F : R →+* V →L[ℂ] V) (β : R) [IsDomain R] [Module.Finite ℤ R]

/-- B is a positive definite hermitian form with Riemann form integral on L, the action F of R
preserves L with ā adjoint to a, and β̄ = 1 − β. -/
structure IsHermitianAction where
  map_mem a : ∀ l ∈ L, F a l ∈ L
  conj_symm x y : B x y = conj (B y x)
  pos : ∀ x ≠ 0, 0 < (B x x).re
  adjoint a x y : B (F a x) y = B x (F (star a) y)
  riemannForm_integral : ∀ᵉ (l ∈ L) (m ∈ L), ∃ n : ℤ, B.riemannForm l m = n
  star_eq_one_sub : star β = 1 - β

variable {L} {B} {F} {β} {x : V} {y : V} {f : V → ℂ} (h : IsHermitianAction L B F β) (a : R)
  [NeZero a]

instance : NeZero (star a) := ⟨by simp [ne]⟩

omit [StarRing R] [IsDomain R] [Module.Finite ℤ R] in
lemma action_comm r s x : F r (F s x) = F s (F r x) := congr($((Commute.all ..).map F) _)

omit [StarRing R] in
lemma action_injective : (⇑(F a)).Injective := (exists_smul_eq_mul ℤ 1 (ne a)).elim fun b ⟨_, r,
  e⟩ x y k ↦ by simpa [k, r, action_comm a, ← Int.cast_smul_eq_zsmul ℂ] using congr(F $e x = F $e y)

omit [StarRing R] in
@[simp] lemma action_isInvertible : (F a).IsInvertible :=
  ⟨(ofInjectiveEndo _ (action_injective a)).toContinuousLinearEquiv, rfl⟩

namespace IsHermitianAction

/-- The canonical multiplier x ↦ exp(πi E(βx, x)) of the hermitian data, where E is the Riemann
form of B. -/
@[simp] abbrev multiplier (_ : IsHermitianAction L B F β) := canonicalMultiplier B (F β)

/-- Normalised translation by x, acting on functions V → ℂ: the twisted translation
`thetaShift` for B, divided by exp(πi E(βx, x)), E the Riemann form of B. -/
@[simp] abbrev normShift (_ : IsHermitianAction L B F β) := normalizedShift B (F β)

/-- The lattice a⁻¹L: the additive subgroup of the vectors y of V with ay in L, where a acts
through F. -/
def divLattice (_ : IsHermitianAction L B F β) a := L.toAddSubgroup.comap (F a).toAddMonoidHom

/-- The kernel of multiplication by a on the torus V/L. -/
abbrev MulKernel := _ ⧸ L.toAddSubgroup.addSubgroupOf (h.divLattice a)

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in
@[simp] lemma map_divLattice_mem (z : h.divLattice a) : F a z ∈ L := z.2

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in
lemma out_mem_iff_eq_zero (z : h.MulKernel a) : z.out.1 ∈ L ↔ z = 0 :=
  (out_eq' z ▸ eq_zero_iff _).symm

include h

section

omit [IsDomain R] [Module.Finite ℤ R]

end

variable [IsFullRankLattice L]

lemma card_mulKernel : Nat.card (h.MulKernel a) = (F a).det * conj (F a).det :=
  relIndex_comap_lattice (h.1 a) (action_injective a)

instance : Fintype (h.MulKernel a) := AddSubgroup.fintypeOfIndexNeZero (ne_of_apply_ne _
  ((h.card_mulKernel a).trans_ne (by simp [det_eq_zero_iff_ker_ne_bot, ker_eq_bot,
  action_injective])))
