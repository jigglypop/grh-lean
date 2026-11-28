import Lib.DiscreteSeries.Bessel.UnipotentCoords

/-! General lemmas of measure and integration (textbook or folklore).

Part of: Schur orthogonality; coefficients of integrable discrete series are cusp forms (known
result; see Lib.DiscreteSeries.CuspKernel.CircleMean).

This file: Definitions: convolution, Bessel functions, unitary action of U(κ).
Schur orthogonality: convolution with reproduced functions is an isometry up to the degree. -/

open Matrix MeasureTheory ContinuousLinearMap ENNReal InnerProductSpace

/-- The convolution F*x of a vector-valued function F and a complex function x on G: the
function y ↦ ∫ x(a⁻¹) F(ya) da. -/
noncomputable def convolve {G E} [Group G] [MeasureSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (F : G → E) (x : G → ℂ) y := ∫ a, x a⁻¹ • F (y * a)

variable {𝔰 : Shape} {I} [Fintype I] (rep : U (1 : Matrix 𝔰.κ _ ℂ) →* unitaryGroup I ℂ)

/-- Bessel function: F : G₁ → ℂ^I bounded measurable, F(ny) = exp(σ(n) − conj σ(n))F(y) for n in
`besselU`, σ = `simpleRootSum`, and F(hy) = rep(h)F(y) for h in U(κ). -/
structure IsBesselFunction (F : 𝔰.G₁ → EuclideanSpace ℂ I) extends IsBoundedMeasurable F where
  map_U : ∀ n ∈ besselU, ∀ y, F (n * y) = wave (simpleRootSum n) • F y
  map_H h y : F (embedH h * y) = toEuclideanCLM (𝕜 := ℂ) (rep h) (F y)

attribute [local simp] Complex.mul_conj' integral_div integral_smul mul_smul convolve
  inner_smul_right mul_assoc mul_div norm_smul

variable {G E} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasureSpace G] {F : G → E}
  [BorelSpace G]
  [(@volume G _).IsHaarMeasure] {x z ψ c : G → ℂ} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {ν} [SFinite ν] {S : Subgroup G} {ρ : Measure S} [SFinite ρ] [HasCutoff ρ G]
  [ρ.IsInvInvariant] (hν : orbitMeasure ρ volume = ν) (hc : ∀ s, ‖c s‖ = 1) (hF :
  IsBoundedMeasurable F) {d : ℝ} (hL : ∀ s ∈ S, ∀ y, F (s * y) = c s • F y) (h2 :
  Integrable F ν) (hx : Integrable x) (K : IsIdempotentKernel ψ)
  (hd : ψ 1 = d) (fx : convolve F ψ = F) (hb : IsBoundedMeasurable ψ) (ex : convolve ψ x = x)

variable [(@volume G _).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]

namespace IsBoundedMeasurable

include hF hx

include hν hc hL h2 K hd fx hb ex
