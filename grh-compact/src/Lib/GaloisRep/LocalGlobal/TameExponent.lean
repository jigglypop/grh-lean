import Lib.ClassField.Local.ArtinMapAtPlace
import Lib.LocalGL.Green.GreenTau

/-! Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

This file: Fundamental tame characters of inertia; existence of exponents; link with local
reciprocity. -/


open NumberField Polynomial Ideal Quotient IsAlgClosed Fint IsLocalRing RingHom algebraMap
variable {E : Type} [Field E] [EmbeddedNumberField E] (w : FinPlace E) (A : ClosurePlace) {K : Type}
  [Field K] [Algebra (ResField w) K] (T) [IsFaithfulMulChar K T] (f) (s : Gal(Ω/E)) (a)

/-- With Q = q_w^f > 1: s lies in inertia at A and T(residue in K of sz/z) = exp(2πi/(Q−1))^a,
for some z with z^{Q−1} in E a uniformiser. -/
def IsTameExponent := IsPlaceOver A w ∧ f ≠ 0 ∧ s ∈ inertiaGroup _ A ∧ ∃ (φ : 𝓞 Ω →+* K) (π : E)
  (z : Ω) (t : 𝓞 Ω), centrePrime Ω A ≤ ker φ ∧ (∀ x : 𝓞 E, φ x = (x : ResField w)) ∧ IsUniformiser A
  π ∧ z ^ (w.q ^ f - 1) = π ∧ t = s z / z ∧ T (φ t) = .exp (2 * Real.pi * .I / (w.q ^ f - 1 :)) ^ a

variable {w A f s a}
open Nat

/-- Whenever `IsTameExponent` relates s to the exponent a, P holds for s and ∏_x (X −
ι(T(x)^a)), over the roots x of c in K with multiplicity. -/
def IsLabelledAt {ℓ} [ThePrime ℓ] [PadicIso ℓ] A T f (P : _ → _ → Prop) (c : (ResField w)[X]) :=
  ∀ ⦃s a⦄, IsTameExponent w A T f s a → P s ((c.aroots K).map fun x ↦ X - C (ιℓ ((T ^ a) x))).prod

