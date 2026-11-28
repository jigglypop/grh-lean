import Lib.General.LinearAlgebra.BlockMatrices
import Lib.LocalGL.Shintani.ShintaniLifting
import Lib.GaloisRep.BaseChange.BaseChangeEigenchar

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Base change keeps a depth-zero label at an inert place via Shintani lift. -/


open NumberField Representation Function Fint ComplexConjugate FiniteField Module SemidirectProduct
  algebraMap
variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Fintype n] {w :
  FinPlace E} (χ : GL n (ResField w) → ℂ)

/-- The function on GL_n(E_w) equal to the complex conjugate of χ(g mod w) for g in GL_n(O_w),
and 0 elsewhere. -/
noncomputable def inflateConj g := if h : _ then conj (χ (reduceGL ⟨g, h⟩)) else 0

attribute [local simp] inflateConj mem_localCongruence_zero mul_mem_cancel_left mul_mem_cancel_right
  locMap_mem_Kw atPlace_baseChangeGf atPlace_galoisGf
attribute [local simp ←] MulMemClass.mk_mul_mk algebraMap_ResField_eq_zero

variable [Algebra E E']

variable [CMOver E E'] {u : FinPlace E'} {μ} [hμ : IsStep E' μ] (hw) (hu : _ ≠ u) (h : ∀ u',
  .below E u' = w ↔ u' = u) (hD : ∀ x, μ (locIdele w x) = 1) [Algebra (ResField w) (ResField u)]
  (hR : ∀ x : 𝓞 E, ((x : ResField w) : ResField u) = (x : 𝓞 E')) (hq :
  finrank (ResField w) (ResField u) = finrank E E') {Ξ : Hall (ResField w)}
include h hD hR hq
attribute [-simp] SemidirectProduct.mk_eq_inl_mul_inr
