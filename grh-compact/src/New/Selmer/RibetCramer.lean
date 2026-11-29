import Lib.General.LinearAlgebra.PartialDerivComm

/-! Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Ribet's operator by Cramer's rule twice; normalising element; Amitsur for families. -/
seal Finset.univ Finset.sum Finset.prod


open Matrix Algebra Submodule Polynomial MonoidAlgebra Finset
variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [Group G] [CommRing L] [Algebra O L]
  [CommRing R] [Algebra R L] {S : Subalgebra R (Y → L)} [Fintype N] [Ring Λ] [Algebra R Λ]

/-- The R-algebra isomorphism from N × N matrices whose entries are σ × σ matrices over L onto
(N × σ) × (N × σ) matrices over L, flattening blocks. -/
@[simps!] def blockFlattenAlgEquiv N [Fintype N] :
    Matrix N N (Matrix σ σ L) ≃ₐ[R] Matrix (N × σ) (N × σ) L :=
  { compRingEquiv .. with commutes' _ := (comp_diagonal_diagonal _).trans (diagonal_classical _) }


