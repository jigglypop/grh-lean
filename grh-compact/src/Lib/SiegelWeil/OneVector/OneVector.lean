import Lib.Analytic.Landau.PolarLandau
import Lib.SiegelWeil.Formula.SiegelWeilFormula

/-! Known result: Siegel's formula for representing a number by a hermitian form, and local density
bounds. The form here is a sum of at least three norms over a CM field with enough roots of unity, a
splitting character and a self-dual lattice, and any level and test function are allowed. The
singular series is left as one adelic Fourier integral, read off the Siegel-Weil formula, and local
densities are only bounded above, by a zeta value. Source: A. Weil, Acta Math. 113 (1965), Thm 5 for
one vector; for the classical case, C. L. Siegel, Ann. of Math. 36 (1935); H. Braun, Zur Theorie der
hermitischen Formen, Abh. Math. Sem. Hamburg 14 (1941).

This file: Siegel's mean value formula for representing one number by a sum of norms. -/
seal Finset.univ Finset.sum Finset.prod

open NumberField Real Matrix MeasureTheory Complex Finset Function WeilData Space Int AddChar
  GaussianFourier FractionalIdeal CompleteSplitting Splitting Prod Fintype Lagrangian Nat
  FourierTransform MatMul
attribute [-simp] map_vadd vadd_fst vadd_snd setIntegral_measure_zero measure_univ

