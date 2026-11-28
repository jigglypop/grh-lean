import New.TwistedHecke.RootLemma

/-! Part of: An approximate projector from averages over generic matrices (see
New.TwistedHecke.ElementaryDivisors).

This file: Frobenius-power products of generic matrices: monomial weights track the excess up to
error. -/

noncomputable section

namespace TwistingData

open MvPolynomial Matrix Finsupp SetLike IsRealFiltration Ideal.Quotient Fintype Function List Nat
variable {N k W O R} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O] [CommRing R]
  (T : TwistingData N W O) (h : GL (Fin k) W) (s : ZMod N) (r ℓ n d : ℕ) (a a' : Fin k)
  (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R)

/-- For h in GL_k(W) and a letter s, the monoid endomorphism A ↦ ι_s(h)·A·ι_s(h⁻¹) of the k × k
matrices over O, that is, conjugation by ι_s(h). -/
def letterConj := MonoidHom.mk ⟨(h.1.map (T.ι s) * · * h⁻¹.1.map (T.ι s)), by simp⟩
  (by simp [mul_assoc, ← (h.1⁻¹.map _).mul_assoc])

/-- For ℓ and indices a,a', the real function of index b equal to (indicator of b=a' minus
indicator of b=a) divided by P^ℓ. -/
def indexWeight b := (ite (b = a') 1 0 - ite (b = a) 1 0) / (T.P ^ ℓ : ℝ)

variable {r ℓ n d s a a' h ψ β γ ν}
attribute [local simp] weight_eq_sum sum_prod_type_right indexWeight letterConj mul_sub map
  Matrix.mul_apply letterMatrix deepIndicator
