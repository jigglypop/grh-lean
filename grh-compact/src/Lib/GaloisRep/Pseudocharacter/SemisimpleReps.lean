import Lib.General.LinearAlgebra.CommonEigenvectors

/-! Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a
lattice (known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).

This file: Wedderburn tools, Brauer-Nesbitt, Clifford, representation from a trace, continuity from
the trace. -/

open Algebra ConjAct Fintype IsArtinianRing LinearMap Matrix Pi Submodule Units

attribute [local simp ←] single_mul_left

attribute [local simp] sum_sigma Matrix.mul_assoc Matrix.mul_sum Matrix.sum_mul

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [Fintype N] {m} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

/-- The product ∏_i M_{d_i}(k) of the matrix rings of sizes d_i over k, for a finite family of
natural numbers d_i. -/
abbrev PiMat k (d : Fin m → ℕ) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) k

/-- The R-algebra homomorphism from ∏_i M_{m_i}(R) to matrices indexed by the disjoint union of
the m_i, sending a family of square matrices to the block diagonal matrix. -/
@[simps!] noncomputable def blockDiagonalAlgHom {R o} {m : o → Type} [CommRing R] [DecidableEq o]
  [Fintype o] [∀ i, Fintype (m i)] : (∀ i, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i, m i) (Σ i,
  m i) R := .mk' (by use! blockDiagonal' <;> simp [Pi.mul_def]) (by simp)

variable {p : Matrix n n k} (f : PiMat k d →ₐ[k] Matrix N N k) (f' : PiMat k d →ₐ[k] Matrix n n k)
  [CharZero k] [IsAlgClosed k] [Ring B] [Group H] [Algebra k B] [Module.Finite k B] (ρ : G →* B)


section

omit [CharZero k] [IsAlgClosed k]

end

