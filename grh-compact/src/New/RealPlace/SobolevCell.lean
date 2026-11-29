import Lib.DiscreteSeries.Bessel.RealMeasures
import New.RealPlace.CellNeighbourhood

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Lower bound for Haar integral via open-cell double coset chart, explicit constant.
Unfolding bound over the Bessel unipotent group when frame entries stay bounded. Schur's bound read
at one section point, via Sobolev chain in derivative words. -/

attribute [-instance] MeasurableSingletonClass.toDiscreteMeasurableSpace

open MeasureTheory Measure Shape ENNReal Matrix.Norms.L2Operator Subgroup

set_option synthInstance.maxSize 999

open Complex ComplexOrder Fintype Matrix Metric Real Set Norms.L2Operator

