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

