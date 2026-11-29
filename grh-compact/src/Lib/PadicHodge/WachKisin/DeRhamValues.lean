import Lib.PadicHodge.WachKisin.KummerChart

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Value fields in B_dR, filtration lemmas, S-linear retractions preserve B_dR^+
relations. -/

open Algebra Finset Submodule IntermediateField.algebraAdjoinAdjoin Lift.FrobGroup

variable {p} [ThePrime p] [Γ : GroupOverGp p]

/-- The ring homomorphism A_inf → B_dR given by φ^{−a} followed by the structure map A_inf →
B_dR. -/
noncomputable def Lift.phiInvToBdR a := (algebraMap _ BdR).comp
    (MulSemiringAction.toRingHom _ Ainf (φ ^ a)⁻¹)

variable [k : Lift.KummerChart Γ] {a : ℕ} {r : Ainf} {n : ℤ} (g : k.galMonoid) {x : BdR}

/-- The subfield 𝒦_a of B_dR generated over the fixed field K' of Γ' by the images of S_B and
φ^{−a}S. -/
noncomputable def Lift.KummerChart.valueField a := IntermediateField.adjoin (localFieldOf Γ')
    (.range fun x : k.bicommutant × k.S ↦ algebraMap _ _ x.1 * phiInvToBdR a x.2)

attribute [-simp] LinearMap.map_smul_of_tower map_smul

omit [Lift.KummerChart Γ] in
@[simp] lemma Lift.phiInvToBdR_eq_zero_iff : phiInvToBdR a r = 0 ↔ r = 0 := by simp [phiInvToBdR,
  inv_smul_eq_iff]

namespace Lift.KummerChart

noncomputable instance : MulSemiringAction k.galMonoid BdR :=
  .compHom _ ((toGp.comp snd).domRestrict _)

instance : SMulDistribClass k.galMonoid Ainf BdR := ⟨fun ⟨_, γ, rfl⟩ ↦ smul_distrib_smul (toGp γ)⟩

@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r =
  phiInvToBdR a (g • r) := by simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

lemma phiInvToBdR_mem_valueField (s : k.S) : phiInvToBdR a s ∈ valueField a :=
  IntermediateField.subset_adjoin _ _ ⟨(1, s), by simp⟩

@[simp] lemma coord₀_one : k.coord₀ 1 = 1 := k.coord₀_coe 1

