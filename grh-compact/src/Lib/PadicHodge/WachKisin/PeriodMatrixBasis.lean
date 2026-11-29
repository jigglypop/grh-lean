import Lib.PadicHodge.WachKisin.ChartScalars

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Kisin lattice of a period matrix is free and dense up to p-powers. -/

attribute [-instance] Subalgebra.moduleLeft

namespace Lift

open Ainf BPlus Fintype RingHom Function Algebra Matrix Amax Fact Ideal
variable {p} [ThePrime p] {d : Type} (c : Chart) [Fintype d] (U : Matrix d d BPlus) (h : ℕ) (v :
  Ainfˣ)

@[simp] lemma tau_ne_zero : tau ≠ 0 := ne_zero_of_map theta_tau_ne_zero

namespace Chart

lemma associated_E_mul_tau_mu : Associated (c.E * tau) mu :=
  xi_mul_tau ▸ c.associated_E_xi.mul_right _

lemma associated_smul_E g : Associated c.E.1 ((g : Gp p) • c.E) := (associated_smul_of_dvd g
  (by simp [c.associated_E_xi.dvd_iff_dvd_left, ← theta_eq_zero_iff_xi_dvd, theta_E])).symm

/-- U over B^+ is a period matrix: UW = (Eτ)^h for some W; φU = vUF, F over S_B invertible over
B^+; each g fixing Λ and θ(z) has ρ over A_inf with ρ·gU = U; E^h ∣ Uy implies E^h ∣ U·f̂(y)
(`Lift.Chart.extendToBPlus`). -/
structure IsPeriodMatrix where
  exists_inv : ∃ W, U * W = (c.E * tau) ^ h • 1
  exists_frob : ∃ F F', (∀ i j, F i j ∈ c.bicommutant) ∧ F' * F = 1 ∧ U.map frobEnd = v • (U * F)
  exists_gal g : c.FixesThetaZ g → ∃ ρ, .map ρ ainfToBPlus * g • U = U
  hat_stable f y : (∃ w, U *ᵥ y = c.E.1 ^ h • w) → ∃ w, U *ᵥ c.extendToBPlus f ∘ y = c.E.1 ^ h • w


variable {c U h v} (hU : c.IsPeriodMatrix U h v)
include hU

namespace IsPeriodMatrix

