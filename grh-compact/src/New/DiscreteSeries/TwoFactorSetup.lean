import Lib.General.LinearAlgebra.FramedCoefficient

/-! Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Steep parameters, phase cancellation; integrand is large only near diagonal U(X). -/

noncomputable section

open Finset Matrix Norms.Frobenius Complex ComplexConjugate Set ComplexOrder Int HCParam Sgn


variable {n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {ε} (l : @HCParam n ε) {η}
  (k : @HCParam m η) (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M} (e : X ⊕ Fin M ≃ n) (φ :
  S → ℂ) {u : Matrix X X ℂ}

/-- For a pair of matrices x = (x₁, x₂), the number tr(Λx₁) − tr(Λ'x₂), with Λ, Λ' the diagonal
matrices of the weights `HCParam.lowestKType` of l and k. -/
def HCParam.phase (x : Matrix n n ℂ × Matrix m m ℂ) :=
  (intDiagonal l.lowestKType * x.1).trace - (intDiagonal k.lowestKType * x.2).trace

/-- With indices numbered by X and 0 ≤ i < M: sign + and Λ = 0 on X; on the rest, signs (−1)^i
and Λ strictly decreasing within [−3B, −B]. -/
structure IsSteep where
  sign_inl x : ε (e (.inl x)) = 1
  sign_inr i : ε (e (.inr i)) = (-1) ^ i.1
  weight_eq_zero x : l.lowestKType (e (.inl x)) = 0
  weight_strictAnti : StrictAnti fun i ↦ l.lowestKType (e (.inr i))
  weight_mem i : (l.lowestKType (e (.inr i)) : ℝ) ∈ Icc (-3 * B) (-B)

/-- For a homomorphism j : S → U(diag ε) × U(diag η) and s in S, the pair of matrices (g − 1, g'
− 1), where j(s) = (g, g'). -/
abbrev subOnePair s := ((j s).1.1.1 - 1, (j s).2.1.1 - 1)

/-- For parameters l = 2λ, k = 2λ', j(s) = (g, g') and any function φ on S, the function θ(s) =
ψ_λ(g) conj(ψ_λ'(g')) e^{−φ(s)}. -/
def HCParam.laplaceIntegrand s := l.dsCoeff (j s).1 * conj (k.dsCoeff (j s).2) * cexp (-φ s)

/-- Hypotheses for Laplace's method on S, j(s) = (g, g'): `IsSteep`; φ = tr Λ(g−1) − tr
Λ'(g'−1), additive, imaginary; tr(g−1) = tr(g'−1); j(S) contains U(X) diagonally; sign and
size conditions on Λ'. -/
structure IsTwoFactor extends IsSteep l B e where
  phase_eq s : l.phase k (subOnePair j s) = φ s
  trace_eq s : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  phase_mul s t : φ (s * t) = φ s + φ t
  re_phase s : (φ s).re = 0
  sign_weight_right x : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0
  weight_bounds_right i i' : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)
  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s, subOnePair j s = (inclMatrix ℂ (e ∘ .inl) *
    (u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ, inclMatrix ℂ τ * (u - 1) * (inclMatrix ℂ τ)ᴴ)

attribute [local simp] diagonal_apply phase Matrix.mul_apply

variable {l k j τ B e φ}

open MatMul
