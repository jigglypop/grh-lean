import Lib.General.LinearAlgebra.PartnerAlgebra

/-! Known result: Gauss sums of a character of the determinant over matrix rings. Only
one-dimensional ramified characters are treated, and the exact value is not computed. Only the
eigen-relation, the vanishing at singular index and the modulus are obtained, for matrices over a
finite ring and for scalars over the integers of a product of local fields. Source: T. Kondo, On
Gaussian sums attached to the general linear groups over finite fields, J. Math. Soc. Japan 15
(1963) 244–255; for the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K.
Conrad, Gauss and Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's
thesis §2.5.

This file: Cut-off ramified character: periodic, of norm one on units, locally constant. The cut-off
inverse character is multiplicative on integers. Standard ramified data given by determinants; they
are partners and Schwartz-Bruhat. Local Gauss sum from the residue ring; three-block integral frames
and standard data. Invariance under block translations implies invariance under shears of standard
data. -/

noncomputable section

variable {F} [SemilocalField F] {χ : MulChar F ℂ} [h : TameLocalChar χ]

lemma TameLocalChar.norm_eq_one {t} (u : IsIntegralUnit t) : ‖χ
  t‖ = 1 := by simpa [← h.resChar_spec.2, invOnUnits, u] using (h.resChar.isOfFinOrder
  (((@isIntegralUnit_iff_isUnit _ _ ⟨t, u.1⟩).1 u).map h.reduction).isOfFinOrder).norm_eq_one

open Matrix SemilocalField schwartzBruhat MeasureTheory Fintype Fint MatMul
variable {F : _} [SemilocalField F] {a b n : Type} [Fintype b] [Fintype n] (e :
  b ⊕ a ≃ n) (χ : MulChar F ℂ) (s : Matrix b n F)

/-- The standard datum of s: y ↦ χ⁻¹(det sy) if y is integral and det sy is a unit of O, and 0
otherwise. -/
def stdColDatum (y : Matrix n b F) := ite (IsIntMatrix O y) (invOnUnits χ (s * y).det) 0

variable {χ s} {Ψ : Matrix n b F → ℂ}

variable (χ) [hχ : TameLocalChar χ]

variable (F : _) [SemilocalField F] (m n p a : Type) [Fintype m] [Fintype n] [Fintype p] {χ : _}

/-- An integral invertible matrix over F cut into column blocks (K I L), with its integral
inverse cut into row blocks K′, I′, L′. -/
structure IntegralFrame where
  (K L : Matrix m p F) (I : Matrix m n F) (K' L' : Matrix p m F) (I' : Matrix n m F)
  spec : let P := fromCols K (fromCols I L); let Q := fromRows K' (fromRows I' L')
    IsIntMatrix O P ∧ IsIntMatrix O Q ∧ P * Q = 1 ∧ Q * P = 1

variable {F m n p a} (A : IntegralFrame F m n p)

omit [Fintype p] in
@[simp] lemma submatrix_id_mul {c} (f : c → a) (M : Matrix a n F) (N : Matrix n p F) :
    M.submatrix f id * N = (M * N).submatrix f id := rfl
