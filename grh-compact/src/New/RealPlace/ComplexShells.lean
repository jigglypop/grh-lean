import New.RealPlace.LocalTheorem
import New.RealPlace.ComplexGauge

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Summing the local theorem over shells at C; explicit band bound for forms. -/

noncomputable section


open MeasureTheory Size Fintype Real Level Shape ENNReal Finset Gauge RealPlaceSizes
variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] (F : C(𝔰.G₁, EuclideanSpace ℂ I))
  {p q : ℕ → ℂˣ} {ρ L t ε b : ℝ} {rep F₀ n W}

/-- A pair (F₀, F) of a Bessel function and its cut satisfying `IsCutPair` b n, with numerical
conditions: ρ a fixed power of b, |κ| = s + 3(ϱ+1) + 2, and lower bounds on ρ, s, |κ|, ϱ, b. -/
structure IsCutBessel rep ρ s b F₀ n extends IsCutPair b n rep (·.rec F₀ F), RealPlaceSizes 𝔰 ρ s b

namespace IsCutBessel

variable {F} (hF : IsCutBessel F rep ρ s b F₀ n) (hj : j ≤ 𝔰.ϱ)

include hj
