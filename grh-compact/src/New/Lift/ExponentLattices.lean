import Lib.PadicHodge.WachKisin.FrameTheorem

/-! Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Lattices with prescribed exponents at each E_a, cost of Galois steps, retraction API. -/

noncomputable section

open Finset Algebra MulAction MulSemiringAction NeZero Pointwise Polynomial Set Submodule
  Lift.FrobGroup

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule SubsemiringClass.toCommSemiring

attribute [-simp] IsUnit.dvd IsUnit.dvd_mul_left IsUnit.mul_left_dvd span_coe_eq_restrictScalars
  map_smul pow_eq_one_iff smul_algebraMap

variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]

seal WittVector.eval

variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)

namespace Lift.KummerChart.JumpLattice

/-- The x in `kisinLocAinf` (A_inf·𝒩, 𝒩 = `kisinLoc`) at the letter i with exponents c:
μ(φ^{−a}x) ∈ t^{c(a,u)}B_dR^+ for all a
and all forms μ of type u ∈ U at σ^{−a}i, the letter a steps before i (`Letter.stepBack`). -/
def withExponents : Submodule Ainf L.Ambient := L.kisinLocAinf ⊓ L.letterPart i ⊓ ⟨⟨⟨{x | ∀ a,
  ∀ u ∈ L.U (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u, valueAt a μ x ∈ hodgeFil
  (c a u)}, by aesop⟩, by simp⟩, by simp_all [valueAt, frobGroup_smul_smul, smul_of_tower_mem]⟩

variable {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {l : ℕ} {n u : ℤ} {L' c' μ} {x : L.Ambient} {g :
  galMonoid} (F : L.Hom L')

@[simp] lemma valueAt_zero : L.valueAt 0 μ x = μ x := by simp [valueAt]

seal SMul.comp.smul

