import Lib.General.LinearAlgebra.BlockMatrices

/-! Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Stabiliser subgroup, data on columns; on that subgroup the datum is a product. -/

open Matrix

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [Fintype N] (χ : MulChar R ℂ)
  (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N)

/-- The columns of the square matrix z outside the image of e are those of the identity matrix. -/
abbrev FixesColsOff z :=
  z * (1 - inclMatrix R e * (inclMatrix R e)ᵀ) = 1 - inclMatrix R e * (inclMatrix R e)ᵀ

/-- The subgroup of A in GL_N(R) whose columns outside the image of e are those of 1 and with
w·φ(A) = w. -/
noncomputable def rowStabilizer : Subgroup (GL N R) := .copy (s := {A | FixesColsOff e A.1 ∧
  w * A.1.map φ = w}) (MulAction.stabilizer .. ⊓ ((MulAction.stabilizer _ w.row).comap
  Units.opEquiv.symm.toMonoidHom).unop.comap (GeneralLinearGroup.map φ)) rfl

