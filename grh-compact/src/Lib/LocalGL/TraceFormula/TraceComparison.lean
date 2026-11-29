import Lib.LocalGL.TraceFormula.ChangingSigns
import Lib.Weil.Periods.FiniteBesselGroup
import Lib.DiscreteSeries.Character.FormalDegree
import Lib.Adelic.CuspForms.ReproducingKernel

/-! Known result: Comparison of simple trace formulas for unitary groups that differ only at real
places. The form here uses integrable idempotent kernels of very regular discrete series in place of
pseudo-coefficients, elliptic test functions, and a CM field containing the 5040th roots of unity
with an even number of infinite places. Convergence is obtained by packing, with no truncation and
no endoscopy. Source: Labesse, Changement de base CM et séries discrètes (2011), Thm 5.4 and its
proof; Arthur and Clozel (1989), ch. 1, Lemmas 2.4-2.6; integrable test functions as in Knightly and
Li, Traces of Hecke operators (2006).

Known result: Selberg principle, that orbital integrals of an idempotent vanish off the elliptic
set. The form here is for a minimal convolution idempotent with polynomial decay on a product of
groups U(p,q), inside the adelic orbital integral of a rational point with irreducible
characteristic polynomial. If that integral is non-zero, all eigenvalues have absolute value 1.
Source: Harish-Chandra, Discrete series II, Acta Math. 116 (1966), Thm 11; Blanc and Brylinski,
Cyclic homology and the Selberg principle, J. Funct. Anal. 109 (1992); Hochs and Wang, Orbital
integrals and K-theory classes (2019), Cor 4.8.

This file: Equal Hecke traces on unitary groups differing at real places; Selberg principle. -/

noncomputable section

open NumberField MeasureTheory Measure Matrix Polynomial Module Subgroup Complex Norms.L2Operator
  MulAction Pointwise Finset InnerProductSpace Equiv ComplexOrder ProbabilityTheory
  Fintype Real ConjAct ENNReal


variable {E n : Type} [Field E] [CMType E] [Fintype n] {s} (V : Space E n s) {B}
  (hE : Even (numInfPlaces E)) (hB : 16 * finrank ℚ E * (card n + 1) ^ 3 ≤ B) {Ω :
  Set
  (Gf E n)} (hΩ : IsCompact Ω) (hi : ∀ g ∈ Ω, ∃ w, Irreducible (g.atPlace w).1.charpoly) {k : _ → ℂ}
attribute [-simp] inv_mul_cancel₀ isConj_iff inv_mul_cancel_left₀ IsUnit.inv_mul_cancel_left
  mul_inv_cancel_left₀ IsUnit.mul_inv_cancel_left mul_inv_cancel_comm_assoc

namespace Space

/-- For a rational γ in U(J)(E), seen in G, the function x ↦ k((x⁻¹γx)_∞)·1_Ω((x⁻¹γx)_f) on G,
for k a function on G_∞ and Ω a subset of G_f. -/
def geometricTerm (k : _ → ℂ) (Ω : Set _) γ x :=
  k (x⁻¹ * V.ratEmbed γ * x).1 * Ω.indicator 1 (x⁻¹ * V.ratEmbed γ * x).2

@[fun_prop] lemma measurable_geometricTerm (hΩ : IsCompact Ω) (hm : Measurable k) γ : Measurable
  (V.geometricTerm k Ω γ) := by fun_prop (disch := exact hΩ.measurableSet) [geometricTerm]

include hi

include hB hΩ

omit hΩ hi
variable {K : Subgroup (Gf E n)} [hK : IsLevel K] {h : Gf E n}
  (hh : ∀ g ∈ h • SetLike.coe K, ∃ w, Irreducible (g.atPlace w).1.charpoly)
include hE hh

