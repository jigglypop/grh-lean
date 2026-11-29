import Lib.DiscreteSeries.Bruhat.ComplexPlace

/-! Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
(known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).

This file: Product of Heisenberg floor measures equals coordinate Haar measure on the unipotent
group. -/
seal Finset.univ Finset.sum Finset.prod


open Matrix MeasureTheory Measure Fintype Real Finset
variable {𝔰 : Shape}
attribute [-instance] MeasurableSingletonClass.toDiscreteMeasurableSpace

