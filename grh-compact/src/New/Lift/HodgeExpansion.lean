import New.Lift.ExponentLattices

/-! Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

This file: Galois operators (g-1)/zτ deepen Kisin module elements at explicit cost in p. Exponent
lattices: Frobenius shift, standard exponents give Frobenius pullbacks, exponents add under
pairings. -/

noncomputable section

attribute [-simp] map_smul smul_algebraMap_eq_algebraMap_smul

namespace Lift.KummerChart.JumpLattice

open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)

instance : Module ℤ_[p] L.kisinLoc := inferInstance

/-- For an A_inf-submodule Q of W(C^♭)⊗L, the Z_p-submodule of B =
`Lift.KummerChart.JumpLattice.kisinLoc` of the elements that lie in Q. -/
abbrev locKisinPart := (Q.restrictScalars ℤ_[p]).comap (L.kisinLoc.subtype.restrictScalars _)

/-- The Z_p-module of the x in W(C^♭) ⊗ L that are invariant modulo Q: gx − x lies in Q for all
g in Γ'. -/
def invariantsMod := (⨅ g : k.galMonoid, (Q.restrictScalars ℤ_[p]).comap
  (toLinearMap _ _ g - 1)).copy {x | ∀ g : k.galMonoid, g • x - x ∈ Q} (by aesop)

/-- The exponents hi(a, u) where lo(a, u) > 0 and min(hi(a, u), 0) elsewhere; an element of 𝒩
with exponents lo and deep for hi has them. -/
@[simp] abbrev improvedExponent (lo hi : ℕ → ℤ → ℤ) a u :=
  min (hi a u) (ite (0 < lo a u) (hi a u) 0)

variable {p : _} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O : _} {L A C :
  Lift.KummerChart.JumpLattice O} (b
  : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier) {x : L.Ambient} {y : A.Ambient}

variable {b} {i : Letter} {n : ℤ} {μ : L.Functional} {l : ℕ} {c : ℕ → ℤ → ℤ}

/-- The family of exponents c shifted by l levels: the value at (a, u) is n for a < l and c(a −
l, u) for a ≥ l. -/
@[simp] abbrev frobExponent l (n : ℤ) (c : ℕ → ℤ → ℤ) a u := ite (a < l) n (c (a - l) u)

