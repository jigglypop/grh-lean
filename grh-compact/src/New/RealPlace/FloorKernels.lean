import Lib.DiscreteSeries.CuspKernel.CircleMean
import New.RealPlace.FlatCharts

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Laws of floor kernels; pairing on one floor is integral of next floor's pairings. -/

namespace Level

open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)

namespace IsPairingKernel

include hk

@[fun_prop] lemma stronglyMeasurable_upperPairing : StronglyMeasurable ↿(F.upperPairing l k) :=
  .integral_prod_right (hk.rec (by fun_prop))

lemma mono (h : j ≤ l) : F.IsPairingKernel l k d :=
  {hk with conj_eq_self := (hk.conj_eq_self · <| floorGroup_anti h ·)}

@[fun_prop] lemma measurable_weightedSquareSum : Measurable ↿(F.weightedSquareSum k · l ·) := by
  fun_induction F.weightedSquareSum k 1 l 1 <;> unfold weightedSquareSum <;> simp_all <;> fun_prop
