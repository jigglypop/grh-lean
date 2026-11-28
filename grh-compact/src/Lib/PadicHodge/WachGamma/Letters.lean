import Lib.PadicHodge.WachGamma.KisinModuleDefs

/-! Kisin modules, with the Galois action trivial modulo the variable and the Hodge–Tate weights
read off. This is the analogue, for the Kisin module of one Kummer chart inside A_inf, of the known
statements on Wach modules. It is stated per unramified embedding of the coefficients, and for the
weights it gives only upper bounds by the multiplicity of each jump. Source: L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004), 1473–1498, §III; N. Wach, Représentations
p-adiques potentiellement cristallines, Bull. SMF 124 (1996), 375–400.

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Functoriality of Kisin modules, projectors to embeddings, pole orders of invariant
forms. -/

open Finset Algebra Module Set Submodule WittVector Lift.FrobGroup

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {L L' :
  Lift.KummerChart.JumpLattice O} {l a b : ℕ} {i i' : Lift.KummerChart.Letter} {n : ℤ} {x :
  L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : Lift.FrobGroup Γ) {μ : L.Functional}

namespace Lift.KummerChart.JumpLattice

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule

attribute [-simp] Algebra.toRingHom_ofId map_one pow_eq_one_iff smul_right_inj

attribute [local simp] frobGroup_smul_smul Nat.cast_smul_eq_nsmul invOf_smul_eq_iff smul_pow

@[simp] lemma Hom.wittMap_smul : ∀ x, F.wittMap (m • x) = m • F.wittMap x :=
  diagTensor_induction (by simp [F.isIntertwining])

@[simp] lemma letterOp_pow_mk n a t : (L.letterOp i ^ n) (no_index (.mk a t)) =
  k.letterTeich i⁻¹ ^ n • .mk a
  (O.ζ.1 ^ n • t) := by induction n <;> simp_all [letterOp, pow_succ', mulZeta, smul_smul, mul_comm]

lemma S_smul (s : k.S) : s • x = s.1 • x := rfl

@[simp] lemma Hom.wittMap_letterProj : ∀ x, F.wittMap (L.letterProj i x) =
  L'.letterProj i (F.wittMap x) := diagTensor_induction (by simp [letterProj])

@[simp] lemma frobEUnit_smul : k.frobEUnit a • x = (k.frobE a).1 • x := (rfl)

/-- The B_dR-linear map sending μ: W(C^♭) ⊗ L → B_dR to the vector of its values μ(1 ⊗ e_l) on a
chosen Z_p-basis (e_l) of L. -/
noncomputable def basisValues : L.Functional →ₗ[BdR] Fin (finrank ℤ_[p] L.Carrier) → BdR :=
  .pi fun l ↦ .applyₗ' _ (.mk 1 (finBasis _ _ l))

@[simp] lemma inr_smul {r : Ainf} (g : Γ) : inr g • r = toGp g • r := rfl
