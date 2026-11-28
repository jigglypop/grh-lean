import Lib.PadicComparison.Descent.ReductionModP

/-! Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Mayer-Vietoris for locally constant functions on two rings with a common localisation. -/

attribute [-simp] map_eq_zero IsIdempotentElem.iff_eq_zero_or_one


open PrimeSpectrum Polynomial CommRingCat Ideal.Quotient IsLocalization IsLocalRing IsAIC Submodule
  Algebra AlgebraMonoidAlgebra Pointwise IsScalarTower Subring Set Filter algebraMap
variable {ι A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra A B]
  [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D] [IsScalarTower A B D] (I : Ideal A)
  [IsScalarTower A C D] (t : B) (s : C) [Away t D] [Away s D] (hts : (t * s : D) = 1)
  (hD : ∀ x : D, IsIntegral A[(t : D), ↑s] x)

include hts hD

