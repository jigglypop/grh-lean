import New.Seesaw.LatticeAndTorsionDefs
import Lib.Weil.Periods.DegreeOfT

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

Part of: Unfolded periods as finite sums with controlled denominators (see
New.Seesaw.SeesawTheorem).

This file: Lattice bases adapted to the flag, their diagonal lines, nearness and glue conditions.
Lattices with equal adapted lines lie in one double coset, by integral Witt. -/

open Fintype Matrix Valued Space WithZero MatMul
variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] {ε s N} {V : Space E ι ε}
  (e : X ⊕ Fin s ≃ ι) (Y : Grading V N X s) (y : Gf E ι)

/-- The numbering of the basis indices used for triangularity: 4i + 1 on the i-th string vector
(0 ≤ i < s) and 2s on the indices of X. -/
def flagOrder i := (e.symm i).elim (fun _ ↦ 2 * s) (4 * ·.1 + 1)

attribute [local simp] blockTriangular_inv_of_blockTriangular ideleLogVal mul_assoc v_inv

/-- The conditions that b is block triangular for `flagOrder`, spans the same Ô-lattice as x, and
has diagonal entry β_i at the i-th string vector. -/
structure Grading.IsAdaptedBasis (x b : GL ι (𝔸f E)) (β : _ → (𝔸f E)ˣ) where
  triangular : b.1.BlockTriangular (flagOrder Y.indexEquiv)
  integral : b⁻¹ * x ∈ intGL ι (Ô E)
  diag_eq i : b (Y.indexEquiv (.inr i)) (Y.indexEquiv (.inr i)) = β i

variable {w} {Y : Grading V N X s} {y : Gf E ι} {b β g g' b' β'} (h : Y.IsAdaptedBasis g b β) (h' :
  Y.IsAdaptedBasis g' b' β')

include h h'

omit h h'

