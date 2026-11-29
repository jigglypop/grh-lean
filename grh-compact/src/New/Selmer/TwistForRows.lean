import New.Selmer.ValueFamilies
import New.Selmer.TwistTheorem
import Lib.PadicHodge.Crystalline.GoodCriterion
import New.Lift.SparseThickLetters
import New.Lift.FewLowJumps
import New.Selmer.DeterminantBound
import Lib.PadicHodge.BlochKato.BlochKato
import Lib.CM.FormalGroup.FormalHeight
import Lib.Weil.Construction.FockThetaFunctions

/-! One anticyclotomic twist makes all Selmer groups short. For finitely many irreducible blocks of Galois representations of lifts, one finite-order anticyclotomic twist ramified at new primes makes, for each of its first m powers, all Selmer groups modulo a given power of ℓ short and the ratios of twisted to untwisted Hecke values barely divisible by ℓ, which limits congruences. Twists of ℓ-power order at new primes that kill a Selmer group or keep L-values barely divisible are known. Related work: Mazur–Rubin, Diophantine stability, 2018; Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Hida, Non-vanishing modulo p of Hecke L-values, 2004. -/

open Matrix Filter Real Module Finsupp Finset CoeffRing Subalgebra RingHom
attribute [-simp] map_smul AlgHom.toRingHom_eq_coe

