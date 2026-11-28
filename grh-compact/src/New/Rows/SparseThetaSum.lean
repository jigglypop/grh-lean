import Lib.Weil.Lift.Staircase

/-! Part of: Products of theta forms detect all good forms (see New.Rows.Separation).

This file: Crude formal degree bound; rotation argument isolating a value at a point where |F| is at
least half its supremum. Sparse
theta sums approximate a matrix coefficient; first minimum of Hom lattices. -/

open MeasureTheory Matrix Norms.L2Operator Finset Fintype AddCircle NumberField
variable {E n} [Field E] [NumberField E] [Fintype n] [Nonempty n] {s m} {B : ℝ} (hn :
  numInfPlaces E * (2 * card n ^ 3) ≤ m) (hm : m ≤ B) (hB : 10 ^ 13 ≤ B) {o} {k w : InfinitePlace
  E → _} (ho : @IsPosFirstOrder n s o) (hu : ∀ τ, IsKDominant s o (w τ)) (hd : ∀ τ,
  IsKDominant s o (k τ)) (hw : ∀ τ,
  HasHolGap s (w τ) (300 * m)) (hk : ∀ τ, HasHolGap s (k τ) (300 * m)) (hk' : ∀ τ i, |↑(k τ i)| ≤ B)

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

attribute [local simp] maxOpNorm abs_of_pos Measure.real

@[bound] lemma one_le_maxOpNorm (h : GInf E s) : 1 ≤ maxOpNorm h :=
  (norm_le_pi_norm _ Classical.ofNonempty).trans' (U.one_le_norm _)

include hn hm hB ho hu hd hw hk hk'

omit hn hm hB ho hu hd hw hk hk'

open BigOperators Circle ComplexConjugate Prod Space WeilData

attribute [local simp] EuclideanSpace.norm_eq Modulus.liftFn_apply Set.indicator firstMinimum_pos
  move_vecAtPoint vecToMat le_of_lt realCoord traceChar vacuumFn

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] {s : _} [Fintype n'] {s'} [Nonempty n]
  [Nonempty n'] {S : Space E n s} (T : Space E n' s')
