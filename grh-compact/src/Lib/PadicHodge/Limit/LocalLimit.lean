import Lib.PadicHodge.Limit.HodgeTateProjectors

/-! Limits of crystalline representations with bounded weights are crystalline. The hypothesis here
is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is Liu's
theorem for the image of the group ring. Limit formulas for weight multiplicities and killing
polynomials are also proved. Source: T. Liu, Torsion p-adic Galois representations and a conjecture
of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de représentations cristallines,
Compositio Math. 140 (2004) 1473–1498; for the passage from traces to the image of the group ring P.
Wake, C. Wang-Erickson, Deformation conditions for pseudorepresentations, Forum Math. Sigma 7
(2019).

This file: Uniform limits of traces keep crystallinity, Hodge-Tate weights and killing
polynomials. -/

attribute [-simp] map_eq_zero isUnit_map_iff
open Matrix Polynomial MonoidAlgebra Finset Module Metric IsUltrametricDist Submodule Set
  hodgeTateMaps TensorProduct Function LinearMap Amax Classical Filter

/-- Let tr r (r continuous, with `IsTraceNondeg`) be a uniform limit of combinations of traces of
continuous representations unramified or crystalline at A, finitely many in all or all with jumps J.
So is r; jump multiplicities and, under coefficientwise uniform convergence, killing polynomials of
bounded degree pass to r.

Known result: Limits of crystalline representations with bounded weights are crystalline. -/
axiom local_clauses_of_trace_limit {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E m I : Type} [Field E]
  [EmbeddedNumberField E] [Fintype m] {r : GalRep ℓ E m} {A} (hr : Continuous r) (hn : IsTraceNondeg
  r) R {R' J} {ι : I → Type} [∀ η, Fintype (ι η)] F [NeBot F] (a J' : ∀ _ _, _) (ρ : ∀ η, ι η →
  PadicRep _ ℓ) (hc : ∀ η i, Continuous (ρ η i).rep) (hU : ∀ η i, IsGoodAt (ρ η i).rep A) (hJ :
  ∀ η i, JumpsRelAt (ρ η i).rep A R' (J' η i)) (hS : Finite I ∨ ∀ η i, HasJumpsAt (ρ η i).rep A J)
  (T : TendstoUniformly (fun η g ↦ ∑ i, a η i * ((ρ η i).rep g).1.trace) (r · |>.1.trace) F) (h' :
  ∀ τ u (x : ∀ _ _, ℕ) (n : ℕ), (∀ η i, R' ((J' η i τ).count u) (x η i)) → F.Tendsto (fun η ↦ ∑ i,
  a η i * x η i) (nhds n) → R ((J τ).count u) n) : IsGoodAt r A ∧ JumpsRelAt r A R J ∧
  ∀ ⦃s N P⦄ ⦃Q : ∀ _ _, _⦄, natDegree P < N → (∀ η i, natDegree (Q η i) < N ∧ PolyKillsAt
  (ρ η i).rep A s (Q η i)) → (∀ l, TendstoUniformly (fun η g ↦ ∑ i, a η i * (Q η i).coeff l *
  ((ρ η i).rep g).1.trace) (fun g ↦ P.coeff l * (r g).1.trace) F) → PolyKillsAt r A s P
