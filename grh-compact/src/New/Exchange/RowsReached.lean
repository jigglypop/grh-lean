import New.DiscreteSeries.RestrictionLemma
import New.Exchange.TriangleArrows

/-! Every row pairs with a restriction of explicit level. Every nonzero form of level g on the
indefinite U(Y_0) pairs nontrivially with the restriction of a real translate of a form on a unitary
group of rank one more, descended from a definite group at a principal level of explicit depth, so
the construction of crude rows reaches all rows. Nonvanishing periods via Poincaré series of deep
level and restriction results of Burger–Sarnak type are known. Related work: Prasad–Schulze-Pillot,
Generalised form of a conjecture of Jacquet, 2008; Harris, Testing rationality of coherent
cohomology of Shimura varieties, 2014; Muić, Fourier coefficients of automorphic forms and
integrable discrete series, 2015.

This file: Descent chain is the transpose of the lift chain, hence onto. Form orthogonal to
restrictions of explicit deep level from rank one more vanishes. -/

open ComplexConjugate Finset Matrix MeasureTheory Space Submodule U

open Norms.L2Operator

attribute [-simp] MulMemClass.coe_mul Subgroup.coe_mul

attribute [local simp] prod_eq_zero_iff prod_pos dsKernel abs_of_pos typeKernel mul_assoc ne_of_gt
