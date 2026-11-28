import Lib.General.LinearAlgebra.HaarUnique
import New.TwistedHecke.FrobeniusFactors
import Lib.LocalGL.Green.CuspidalAtScalars

/-! Dimension bounds mod p from flags and a cone volume. For the elementary divisor bound, counting
flags against the volume of a cyclic interlacing cone shows that, mod p, forms whose exponents
nearly obey the Frobenius inequalities in all Levi frames fill at most about one part in the Hecke
operator's degree, and that forms its scaling makes divisible in all frames are rare. Volumes of
interlacing regions, Frobenius amplification and counting by leading terms along flags are known.
Related work: Forrester–Zhang, Corank-1 projections and the randomised Horn problem, 2021 (after
Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over finite fields, Sém. Bourbaki
430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities, 1996.

This file: Flag count; amplification bounds dimension of conditioned forms by flags times lattice
points. Parahoric index times dim `TwistingData.excessCond` is at most (1+κ)m^N; size conditions.
Forms deep in all frames are rare: their mean depth is small. -/

open Module Nat Subgroup Filter Finset Finsupp Fintype Matrix MeasureTheory MvPolynomial Real
  MeasureTheory.Measure

variable {N k W K} [NeZero N] [CommRing W] [IsLocalRing W] [Field K] (T :
  TwistingData N W K) {a a' : Fin k}

instance [Finite (IsLocalRing.ResidueField W)] (τ) :
    (@parahoric k W _ _ τ).FiniteIndex := finiteIndex_of_le (ker_le_comap ..)
