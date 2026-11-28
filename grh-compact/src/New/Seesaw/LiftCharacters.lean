import New.Core.ModuleIndex
import New.Columns.ChainValuation

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Trading denominators at the level prime for a column operator (see
New.Columns.TwistedHeckeType).

This file: Column level at N read as conjugated mirabolic group; restriction keeps valuation, size.
Index bound at N for preimage of the lattice under the Gauss-sum operator power. Splitting
characters of the chain: unramified above the level prime, double splitting. -/
seal Finset.univ Finset.sum Finset.prod

open Finset Fintype Gf IsSplitLevel Matrix NeZero Valued WithZero Equiv

attribute [-simp] WithZero.inv_exp

variable {P} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The set of complex conjugates of the primes `Data.inducedPlace` τ of E above p, as τ runs over
the embeddings in the CM type Φ. -/
noncomputable def Data.nonInducedPlaces := univ.image fun τ ↦ star (D.inducedPlace τ)

variable [PadicPlace D.N] [l : IsSplitLevel D.nonInducedPlaces D.N]
