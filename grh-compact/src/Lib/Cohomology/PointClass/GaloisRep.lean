import Lib.Shimura.Eigenspace.EigenQuotient
import Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology
import Lib.General.Geometry.Lefschetz
import Lib.Cohomology.ProjectiveLine.NormalizationPullback
import Lib.Cohomology.Hodge.PointClass
import Lib.Cohomology.Hodge.DiagonalClass
import Lib.PadicComparison.HodgeTate.HodgeTatePairs

/-! Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
Only non-vanishing and linear independence of the distinct point classes are proved, without duality
or a trace map. The proof treats first P¹, then projective space by products, then a smooth
projective variety by transfer along a finite linear projection. Source: Faltings, p-adic Hodge
theory, JAMS 1 (1988) (compatibility with traces and cycle classes); for the transfer,
Suslin–Voevodsky, Singular homology of abstract algebraic varieties, Invent. Math. 123 (1996),
§§4–6.

Known result: Galois representation cut out of cohomology by a Hecke eigensystem; Eichler-Shimura.
Here the representation is a quotient of total cohomology, not an isotypic part. No dimension or
semisimplicity is claimed, only good reduction, annihilation by the Hecke polynomial and occurrence
of given Hodge-Tate weights. Source: Deligne, Formes modulaires et représentations l-adiques, Sém.
Bourbaki 355 (1969), Thm 4.9; Harris and Taylor, The geometry and cohomology of some simple Shimura
varieties (2001), ch. VII; Wedhorn, Congruence relations on some Shimura varieties, J. reine angew.
Math. 524 (2000).

Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
correspondences. No trace is computed here. If a combination of pull-backs kills the Hodge–Tate
images of the Hodge classes of weight h, then the z^h coefficients of the local terms
det(1−zA)/det(1−A) at simple coincidences add up to zero. Source: M. F. Atiyah, R. Bott, A Lefschetz
fixed point formula for elliptic complexes II, Ann. of Math. 88 (1968) 451-491; G. Kondyrev, A.
Prikhodko, Holomorphic Atiyah-Bott formula for correspondences, Arnold Math. J. (2022); SGA5 III
6.12.

This file: Hodge–Tate images of distinct point classes on a projective variety are linearly
independent. Half of holomorphic Lefschetz formula: killed Hodge–Tate classes force vanishing local
term sums. Galois representation from cohomology: good reduction, Eichler–Shimura relation,
Hodge–Tate weights. -/

open CategoryTheory Function CommAlgCat CutsOutLocus IsUnimodCoords projSpace MvPolynomial Finset
  RingHom Fin CommAlg IsLocalization Away Field Submodule Algebra Ideal EtaleChart
  CartesianMonoidalCategory MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

open AlgebraicGeometry Polynomial Functor

set_option backward.isDefEq.respectTransparency false

seal ellAdicCohom

open Matrix Module ellAdicCohom LinearMap Flat Filter IsEigenQuotient ModuleCat.Algebra Int

attribute [local simp] Model.cosetSum cosetFn smul_sum baseChange_comp
  ValuationSubring.valuation_eq_one_iff

/-- For a model of neat level over a localisation of O_E where safe primes survive, σ : ℂ ≅
ℚ̄_ℓ, and J supported at σ|E, in weights where θ occurs, some continuous ρ : Gal(Ω/E) →
GL_N(ℚ̄_ℓ) satisfies `SphericalClause` at each safe w, with jumps including J and the
Hecke polynomial of σθ_w.

Known result: Galois representation cut out of cohomology by a Hecke eigensystem;
Eichler-Shimura. -/
axiom Model.exists_galois_rep {E} [Field E] [CMBase E] {a d₀} [HasQuadSubfield _ E] {𝔑 ν R}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ] [Algebra E Ω] M
    (hM : ∀ w, IsSafe 𝔑 w → M ≤ w.1.primeCompl) [_root_.IsLocalization M R] [PadicIso ℓ] (θ :
  SafePlace 𝔑 → _) J (hJ : ∀ u ∈ J, 0 ≤ u ∧ OccursInWeight a ν θ u.toNat) : ∃ ρ : PadicRep _ ℓ,
  Continuous ρ.rep ∧ ∀ w, SphericalClause ρ.rep
  OccursIn (if algebraMap E ℂ = · then J else 0) w.1.1 (heckePoly w.1.1.q a (ιℓ <| θ w ·))
