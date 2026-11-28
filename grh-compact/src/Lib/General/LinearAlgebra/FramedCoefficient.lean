import Lib.DiscreteSeries.Rigidity.KernelFixes

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: Hilbert-Schmidt estimates, matrix logarithm and integrated Jacobi formula near the
identity. Lagrange's identity for the top coefficient, with weights at decreasing integer nodes.
Transport of the coefficient, its measure and product formula through a frame to U(J). -/

noncomputable section

open Matrix Finset Norms.Frobenius Complex intervalIntegral ComplexConjugate MatrixOrder WithLp
variable {n} [Fintype n] {ε h} {l : @HCParam n ε} {P X Y : Matrix n n ℂ} {ρ σ : ℝ}

/-- The complex diagonal matrix diag(w) of an integer vector w. -/
@[simp] abbrev intDiagonal (w : n → ℤ) := diagonal (w · : n → ℂ)

variable (p) [@DecidablePred.{1} n p]

/-- The diagonal complex matrix with entry 1 at the indices satisfying the condition p and 0 at
the other indices. -/
def coordProj : Matrix n n ℂ := diagonal (if p · then 1 else 0)

open Polynomial Lagrange Real Calc MeasureTheory

variable {n : _} [Fintype n]

/-- A frame for the complex matrix J with signs ε: an invertible matrix p with pᴴJp = diag(ε). -/
class SignFrame (J ε : outParam _) where (p : GL n ℂ) (gram_eq : p.1ᴴ * J * p.1 = signMatrix ε)

variable {ε : _} {A J} {l : @HCParam n ε} [p : SignFrame J ε] [IsHermInvolution J]

/-- The isomorphism of topological groups U(J) → U(diag ε), g ↦ p⁻¹gp, for an invertible p with
p*Jp = diag(ε). -/
def frameEquiv : U J ≃ₜ* USign ε := .mk (U.conj _ p.2).symm

/-- The function g ↦ ψ_λ(p⁻¹gp) on U(J), for l = 2λ and a frame p with p*Jp = diag(ε). -/
def HCParam.psiInFrame (l : HCParam ε) (g : U J) := l.dsCoeff (frameEquiv g)

omit [IsHermInvolution J] in
@[fun_prop] lemma continuous_psiInFrame :
  Continuous l.psiInFrame := by fun_prop [HCParam.psiInFrame]
