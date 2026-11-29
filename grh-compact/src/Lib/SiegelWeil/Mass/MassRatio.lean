import Lib.SiegelWeil.OneVector.OneVector

/-! Known result: Mass formula for unimodular hermitian lattices, ratio of consecutive masses. This
file gives only the ratio of consecutive masses in large rank, up to an explicit error uniform among
CM fields with enough roots of unity (so unramified over the real subfield), a splitting character
and a self-dual rank-one lattice. The proof uses Siegel's formula for vectors of norm one and a
Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass formula of Shimura, Duke
Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms with small class number
(2016), 4.2.7, 4.2.9.

This file: Ratio of consecutive masses of unimodular hermitian lattices, explicit error uniform in
field. -/

open NumberField Real MeasureTheory Set stdLattice Matrix

/-- For a CM field E with Weil data, f infinite places and root discriminant rd: if 8f ≤ 2^u and
j ≥ 4u + 12, then log(mass_{j+1} / mass_j) differs from f·log(rd^{j+1/2} j! / (2π)^{j+1}) by
at most 2/2^u.

Known result: Mass formula for unimodular hermitian lattices: ratio of consecutive masses. -/
axiom abs_log_mass_ratio_sub_le E [Field.{0} E] [CMType E] [WeilData E] j u (hu : 8 * numInfPlaces
  E ≤ 2 ^ u) (hj : 4 * u + 12 ≤ j) : |log (mass E (j + 1)) - log (mass E j) - numInfPlaces E *
  ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤ 2 / 2 ^ u
