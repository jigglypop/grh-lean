import Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix

/-! Dwork's trick, as an integral crystalline comparison with a uniform denominator. The statement
here is integral over A_max. It uses one multiplier, invertible in B_max, that depends only on the
field and the range of weights, and not on the lattice or its rank. Source: M. Kisin, Crystalline
representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6; M. Kisin, Potentially
semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt, P. Scholze, Prismatic F-crystals
and crystalline Galois representations (2023), proofs of Prop. 5.3 and Thm 7.9.

Part of: Limits of crystalline representations with bounded weights are crystalline (known result;
see Lib.PadicHodge.Limit.LocalLimit).

This file: Dwork's trick: after Frobenius the frame is constant basis times unit over A_max. Uniform
denominator for the integral crystalline comparison over A_max, independent of rank. Limit of
crystalline representations of bounded weights is crystalline (Liu), group-ring form. -/

namespace Lift.Chart

open BPlus Matrix Algebra PowerSeries WittVector Ideal Function NeZero RingHom Finset Nat
variable {p} [ThePrime p] {c : Chart} {d : Type} [Fintype d] {t} (hΛ : c.FixesThetaZ t)

attribute [-simp] isUnit_map_iff smul_of algebraMap_smul RingHom.coe_pow map_smul
  LinearMap.map_smul_of_tower

attribute [local simp] C_eq_algebraMap Subalgebra.algebraMap_def pow_mem extendToBPlus_mul
  extendedCoord_oneIndex_eq_self ite_mem sub_mul Associated.dvd associated_E_xi

lemma tau_mul_z_pow_dvd {n h a} (H : ainfToBPlus (tau * c.z ^ n) ∣ ainfToBPlus (c.E ^ h * a)) :
  tau * c.z ^ n ∣ a := by
  obtain ⟨a, rfl⟩ := @tau_dvd_of_theta_frobEnd _ _ a fun j ↦ by
    grw [c.associated_E_xi.dvd] at H
    obtain _ := theta_iterate_frobEnd_xi j, map_dvd thetaBPlus (map_dvd (frobEnd ^ (j + 1)) H)
    simp_all [coe_pow, ne]
  grw [pow_dvd_of_map _ _ (@z_dvd_of_dvd_E_pow_mul _ _ c h)] <;> simp_all [mul_left_comm,
    mul_dvd_mul_iff_left, ne_zero_of_map c.theta_z_ne_zero]

@[simp] lemma frobEnd_pow_ainfToBPlus_z l : (frobEnd ^ l) (ainfToBPlus c.z) =
  ainfToBPlus c.z ^ p ^ l := by simp [coe_pow, z_eq_teichmuller]

include hΛ

lemma tau_mul_z_dvd_smul_sub {y} (hy : y ∈ c.bicommutant) : ainfToBPlus (tau * c.z) ∣ t • y - y :=
  (c.z_dvd_sub hΛ.1 hy).rec fun b
  h ↦ by grw [h, map_mul, mul_comm, ← dvd_of_thetaBPlus_frobEnd_eq_zero b tau_dvd_of_theta_frobEnd
  fun i ↦ (frobEnd^[i + 1] y).exists_p_pow_mul_eq_amax.rec fun k ⟨a, e⟩ ↦
  (c.exists_pow_mul_extendedCoord_eq_add c.E ⟨0, by simp⟩ a 1).rec fun s ⟨v, _, f⟩ ↦ by
    simpa [← e, Iterate.rec (· ∈ _) hy @c.frobEnd_mem_bicommutant, c.smul_theta_of_fixesThetaZ hΛ,
      mul_add, z_eq_teichmuller, ne, theta_E,
    eq_add_of_sub_eq h, c.z_eq_teichmuller ▸ c.theta_z_ne_zero, -theta_teichmuller, -iterate_succ,
    Commute.iterate_right (smul_frobEnd t) _ _] using congr(thetaBPlus (t • $f - $f))]

end Lift.Chart

open TensorProduct Matrix Module Submodule MulSemiringAction Function algebraMap MonoidAlgebra
  Finset LinearMap Algebra Lift nsmulRange NeZero ContinuousMap Set Metric IsLocalRing PadicInt
  WittVector


attribute [-simp] map_eq_zero

attribute [-instance] LieRinehartAlgebra.toIsScalarTower

variable {p} [ThePrime p] {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {ι : I → Type} [∀ η, Finite (ι η)] (w : Δ →* ℤ_[p][G])
  (σ : PadicRep G p) {R : PadicRep G p}

