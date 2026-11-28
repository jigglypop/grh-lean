import Lib.GaloisRep.Main.HeckeOperatorOfFunction
import Lib.ClassField.Global.Avatars
import Lib.ClassField.HeckeL.AutCharLFunction
import Lib.PadicHodge.Characters.UnramifiedPeriods

/-! In one step of a known theorem
(Galois representations for definite unitary groups),
degree-n polynomials kill most Frobenius elements and a cocharacter with very different exponents
forces rank n. In the literature, Frobenius polynomial relations on a dense set determine a
representation when the n-dimensional one is known and large. Related work: Boston–Lenstra–Ribet
1991; Nekovář, Eichler–Shimura relations and semisimplicity, 2018; Fayad–Nekovář 2019; Harris–Taylor
2001, VII.1.8.

Part of: ℓ-adic avatar of an algebraic Hecke character and its local behaviour (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Degree-n killing polynomials and free cocharacter weights force rank n and characteristic
polynomials. Twisting a Galois representation by an algebraic Hecke character shifts weights and
Hecke polynomials. Sum of distinct irreducible constituents keeps goodness, occurring weights and
killing polynomial. -/

section

attribute [-simp] Matrix.map_mul LaurentPolynomial.single_eq_C_mul_T LaurentPolynomial.T_pow
  det_classical

open Matrix MvPolynomial Polynomial Finset Algebra Fintype Submodule Function ConjAct
  LaurentPolynomial Fin Filter
variable {k K N R S A : Type} [NormedField k] [Fintype N] [CommRing R] [CommRing S] {m n}
  {e : Fin n → ℤ} (y : Matrix N N R) [NormedField K] [NormedAlgebra K k] [CommRing A] [Algebra A R]
  [Algebra A S]

attribute [local simp high] mvPolynomialX_mapMatrix_aeval Matrix.sum_apply coeff_X_mul' comp_def sq
  units_smul_def mul_assoc LaurentPolynomial.algebraMap_apply map_mul ofId
  Finsupp.weight_single isHomogeneous_C_mul_X IsHomogeneous.sum IsHomogeneous.mul

/-- For a square matrix y and m positions a(i), the determinant of the m×m matrix whose (i,j)
entry is the a(i) entry of y^j, 0 ≤ j < m. -/
noncomputable abbrev powMinor m a := (of (flip (uncurry <| y ^ @Fin.val m ·) ∘ a)).det

@[simp] lemma map_powMinor a (φ : R →ₐ[A] S) : φ (powMinor y m a) = powMinor (φ.mapMatrix y) m a :=
  by simp [powMinor, ↓← map_pow, φ.map_det]; rfl

end

variable {E K₀ ℓ} [Field E] [EmbeddedNumberField E] [Field K₀] [NumberField K₀] [ThePrime ℓ]

open Polynomial Units Fintype Matrix Metric Filter Submodule

@[fun_prop] lemma continuous_cycCharIn : Continuous (cycCharIn (Γ := Gal(Ω/E)) (PadicAlgCl ℓ) Ω
  ℓ) := (continuous_algebraMap ..).units_map.comp (continuous_cycChar ℓ)

attribute [local simp] tendstoUniformly_iff trace_blockDiagonal' Finset.mul_sum
