import Lib.Weil.Fock.FockHarmonicCoeff
import Lib.Weil.DualPair.Kronecker
import Lib.General.LinearAlgebra.ExpSurjective
import Lib.DiscreteSeries.Rigidity.CasimirGrowth

/-! Known result: the Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). The
space here is the L¹ (Feichtinger) space of vacuum coefficients instead of the Hilbert Fock space.
No kernel formula is proved, only the derivative and coefficients between harmonic polynomials, with
weighted moments in place of Schwartz seminorms. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).

This file: Derivative of oscillator representation on polynomial vectors is the quadratic
creation-annihilation operator. Real unitary dual pair on Fock space: unitarity, derivative,
positivity on harmonics. -/

open Finset Matrix Heisenberg.IsVacuum Norms.L2Operator

open MvPolynomial ComplexOrder Kronecker MatrixOrder Fintype Algebra.TensorProduct
  NonUnitalStarAlgHom
variable {R C : Type} [Fintype R] [Fintype C] (ε : R → _) (ε' : C → _)

/-- The homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ, that is x ↦ hxg⁻¹ on R×C matrices, from U(ε′) × U(ε)
to the unitary group of the signs ε_rε′_c. -/
noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kron IsHermInvolution.mul_self (by simp [signMatrix, pairSign, diagonal]; aesop)

attribute [local simp] pairHom pairSign smul_smul kroneckerBilinear canonical_commutation

variable {ε ε'} (f : USign ε →* USign ε') (γ : ℤ)

variable {f γ}

variable {ι} [Fintype ι] {η : ι → _} (T : FockDualPair ε ε' ι) (π :
  USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-- π is a continuous unitary representation of U(ε) on Fock space, of norm O(‖g‖^{|R||C|}),
with derivative `oscRows` on polynomials, and ⟨v_P, π(z)v_P⟩ > 0 for z positive definite, P
≠ 0 satisfying `IsHarmonic`. -/
structure OscillatorRep where
  unitary_rep : IsUnitaryRep (Fintype.card ι) π realInner
  derives : IsDerivedAction π (polyVector η) T.oscRows
  inner_pos P z : P ≠ 0 → T.IsHarmonic P → z.1.1.PosDef → 0 < realInner P (π z P)

/-- Commuting representations π of U(ε) and π′ of U(ε′) on one Fock space, each a `OscillatorRep`:
π for the rows of T, π′ for the columns (`FockDualPair.swap`). -/
structure OscillatorPair π' extends OscillatorRep T π where
  column_rep : OscillatorRep T.swap π'
  commute g h : Commute (π g) (π' h)

lemma principalMinor_kronecker_one g p [@DecidablePred (R × C) p] : principalMinor (g ⊗ₖ 1) p = ∏ c,
  principalMinor g (p ⟨·, c⟩) := by
  erw [kronecker_one, ← principalMinor_submatrix (.prodComm ..), principalMinor_blockDiagonal]; rfl
