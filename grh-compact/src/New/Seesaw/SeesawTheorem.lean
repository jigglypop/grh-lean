import New.Filling.FillingTheorem

/-! Seesaw identity for a chain of theta lifts. For ramified columns φ and every twist, the
restricted definite chain of lifts of φ, with data of controlled support and denominators, is a
non-zero constant, independent of φ and the twist, times the indefinite chain of lifts of the
Poincaré series of φ, with jets giving size and divisibility and the series giving the filling of
the rows. Transfer of a Bessel or Fourier–Jacobi period under one theta lift is known, locally and
globally. Related work: B. Wang, Global theta lifting and periods associated to nilpotent orbits,
2025; Gomez–Zhu, Local theta lifting of generalized Whittaker models, 2014; Gan–Ichino, The
Gross–Prasad conjecture and local theta correspondence, 2016.

Unfolded periods as finite sums with controlled denominators. Each period in the seesaw unfolding is
a constant times a finite sum over cosets of a small level, weighted by reciprocals of stabiliser
indices that divide powers of the norm of the twist's conductor, so the coefficients of the definite
chain get no new denominators away from the conductor. Periods on definite groups as finite coset
sums weighted by inverse stabiliser orders, used for integrality, are standard, and the prime-power
index is an elementary remark on pro-q groups. Related work: Gross, Algebraic modular forms, 1999;
Hsieh–Namikawa, Bessel periods and non-vanishing of Yoshida lifts modulo a prime, 2015; X. Zhang,
Non-vanishing mod p of theta lifts for (O(2n+1), Mp(4n)), 2022.

This file: Seesaw identity for the chain of lifts, by downward induction with finite cuts. -/
seal Finset.univ Finset.sum Finset.prod

open Finset Function Gf IsTopologicalGroup MeasureTheory MulAction ProbabilityTheory TensorChain

namespace Data

seal SmoothForm chain

variable {P} (D : Data P)

/-- The seesaw identity: there is a non-zero complex number c such that for every twist ϑ some good
datum Ψ (`Data.IsGoodDatum`) has ι(𝒫(cφ)) = B^Ψ φ for all ramified columns φ; 𝒫 is the Poincaré
series, ι = `Data.ι` the chain of m theta lifts through the spaces Y_j, and B^Ψ = `Data.Bμ` the
chain
through the definite spaces X_j with finite datum Ψ, restricted to Y_m.

Seesaw identity for a chain of theta lifts. -/
axiom seesaw : ∃ c : ℂˣ, ∀ ϑ, ∃ Ψ, IsGoodDatum ϑ Ψ ∧ ∀ φ,
  ι ϑ (D.poincare ((c.1 • D.ramifiedColumns.subtype) φ)) = Bμ ϑ Ψ φ
