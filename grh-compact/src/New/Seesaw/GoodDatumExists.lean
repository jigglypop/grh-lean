import New.Seesaw.AdmissibleEvaluation
import New.Seesaw.PairTensorData

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Constant terms of the chain's finite data are admissible sums with controlled
denominators. An invariant admissible combination yields a good datum computing the definite
chain. -/
seal Finset.univ Finset.sum Finset.prod

open Finset Ideal Matrix Modulus Space TensorProduct TensorChain Weil

namespace Data

attribute [-simp] coe_algebraMap_Ô

attribute [local simp] lastPair middlePair entrywise inclMatrix

variable {P} (D : Data P) (ϑ : D.Twist)

attribute [local simp] Finsupp.sum liftInPairs_pure
