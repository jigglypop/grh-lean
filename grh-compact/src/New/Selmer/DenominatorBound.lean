import New.Selmer.ReciprocityLaw
import Lib.Adelic.CuspForms.BaseLevel
import New.Patching.OnePrimeTie
import New.Selmer.AptTupleDefs
import New.Selmer.RibetElement
import New.Selmer.BaseLevelOfLabel

/-! Denominator of projection to lifts, without the even part. For a twist with short Selmer groups,
the ℓ-adic denominator of the projection to theta lifts, read by pairing integral forms with ones
orthogonal to non-lifts resembling lifts, is bounded by local losses, class number, level and odd
classes, while the even classes, where Vandiver's conjecture lives, cost nothing. Ribet-type bounds,
Taylor–Wiles primes in the residually reducible case and the mass formula case are known. Related
work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method for GL2,
2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2, 2026;
Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.

This file: Denominator of projection to theta lifts bounded without the even classes. -/


open Polynomial Fintype Module Filter Isotypic Real LinearMap LevelPlaces.LevelForm Submodule IsApt
  NeZero PadicInt Units
attribute [-simp] map_eq_zero nsmul_eq_mul Pi.smul_apply

