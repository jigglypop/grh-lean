import Lib.General.LinearAlgebra.ExpSurjective

/-! Part of: Discrete series character on the compact Cartan by orbital integrals; formal degree
(known result; see Lib.DiscreteSeries.Character.FormalDegree).

Part of: Weyl character and dimension formulas for U(n) and products of unitary groups (known
result; see Lib.DiscreteSeries.Character.KTypeMultiplicity).

This file: Laurent polynomials on the torus, Weyl denominators, alternants, leading monomials,
density. -/

noncomputable section

namespace Orbital

open Matrix Finset Int AddMonoidAlgebra UnitAddTorus AddCircle Equiv Function HCParam
variable {n} [Fintype.{0} n] (ε : n → ℤˣ) (l : n → ℤ)

/-- For a tuple x of unit complex numbers, the algebra homomorphism from Laurent polynomials to
ℂ sending the monomial of exponent ν to ∏ x_a^{ν_a}. -/
def torusEval (x : n → Circle) : ℂ[n → ℤ] →ₐ[ℂ] ℂ := lift ℂ ℂ _
  ⟨⟨(∏ a, x a ^ ·.toAdd a), by simp⟩, by simp [zpow_add₀]⟩

/-- The finite set of pairs of indices (a,b) with ε_a = +1 and ε_b = −1. -/
def oppositePairs := univ.filter (ε · = 1) ×ˢ univ.filter (ε · ≠ 1)

/-- The function t on ℤⁿ is antisymmetric under the Weyl group of K: t(γ∘w) = sgn(w) t(γ) for
permutations w preserving ε. -/
def IsWeylAntisymm (t : (n → ℤ) → ℂ) := ∀ w : Perm n, ε ∘ w = ε → ∀ γ, t (γ ∘ w) = w.sign * t γ

variable {ε} (l : HCParam ε) (r) [DecidableRel r] {ν ν'} {P Q : ℂ[n → ℤ]} (w : Perm n)

/-- The Laurent polynomial ∏ (x_a − x_b) over the pairs (a, b) with r(ε_a, ε_b) and l_b < l_a,
for a relation r on signs. -/
def _root_.HCParam.rootProd : ℂ[n → ℤ] := ∏ a, ∏ b with r (ε a) (ε b) ∧ l b < l a,
  (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)

attribute [local simp low] lift_apply' Finsupp.sum funext_iff torusEval IsKDominant IsWeylAntisymm
  mFourier rootProd toCircle_zsmul
  oppositePairs Finsupp.linearCombination sum_ite Matrix.mul_apply diagonal

@[fun_prop] lemma continuous_torusEval : Continuous (torusEval · P) := by continuity

variable {l w} (hl : l.Injective) (x)

include hl
