import Lib.Shimura.IntegralModel.NeatLevel

/-! Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local matching)
(known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Hecke polynomial coefficients, monic of degree n; jumps are distinct. Left translation;
operators attached to test functions and their products with Hecke operators. -/

open Polynomial Finset Set
variable {E n M : Type} [Field E] [CMType E] [Fintype n]

@[simp] lemma coeff_heckePoly {R} [CommRing R] q N t j : (@heckePoly R _ q N t).coeff j =
    (ite (j ≤ N) ((-1) ^ (N - j) * q ^ (N - j).choose 2) 0 : ℤ) * t (N - j) := by
  simp [heckePoly, -map_mul]; grind [sum_eq_single (N - j)]

variable {G G' W : Type _} [Group G] [Group G'] [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ G W) (K : Subgroup G) {J : Subgroup G'} {f : G → ℂ} {F : G' → ℂ}
  (T : Module.End ℂ (levelSpace π K))

attribute [local simp] indicator mul_mem_cancel_left mul_assoc heckeFun_sum

/-- The left regular representation of G on functions G → ℂ: (g·F)(x) = F(g⁻¹x). -/
def leftTranslation : Representation ℂ G (G → ℂ) :=
  ⟨⟨fun g ↦ .funLeft _ _ (g⁻¹ * ·), by aesop⟩, by aesop⟩

variable {π K T}

lemma indicator_subgroup_mul_left {k g} : k ∈ K → indicator K 1 (k * g) =
  (indicator K 1 g : ℂ) := by aesop
