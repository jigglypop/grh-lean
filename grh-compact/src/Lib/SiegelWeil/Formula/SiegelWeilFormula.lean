import Lib.SiegelWeil.Formula.SiegelSets
import Lib.Weil.MixedModel.EquivariantCoefficients

/-! Known result: Siegel–Weil formula in the convergent range. Here a split space of rank 2p is
paired with a hermitian space of rank above 2p, both unimodular at every finite place, over a CM
field with the 5040th roots of unity. The Eisenstein series is a sum over Lagrangians, and the proof
uses one Hecke operator at a split place against the positive Eisenstein series. Source: A. Weil,
Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), n° 52 Thm 5;
method of proof after Andrianov (1979), Harris (1981), P. Garrett, The Siegel-Weil formula in the
convergent range (notes, 2005). -/

open Set Matrix MeasureTheory Filter Fintype Core Space Splitting Lagrangian Metric Subsingleton
  MatMul

/-- Siegel–Weil formula: for S split of rank 2p and rk T > 2p, the norms of the zero terms ev_L
are summable over the Lagrangians L of S, and for every f, h ↦ θ(ω(1,h)f) is integrable on
[U(T)] with mean ∑_L ev_L f.

Known result: Siegel–Weil formula in the convergent range. -/
axiom siegel_weil {E n m p} [Field E] [CMType E]
    [WeilData E] [Fintype n] [Fintype m] [Fintype p] {s t} {S : Space E n s} (T : Space E m t) (P :
  CompleteSplitting S p) (hm : 2 * card p < card m) : Summable (‖Lagrangian.zeroTerm (S :=
  S) T ·‖) ∧ ∀ f, Integrable (θ _ <| splitWeil S T ⟨1, ·⟩ f) T.quotMeasure ∧ ∫ h, θ _ (splitWeil S T
  (1, h) f) ∂T.quotMeasure = T.quotMeasure.real univ * tsum (Lagrangian.zeroTerm T · f)
