import New.Filling.AmplitudeSums
import New.RealPlace.VolumeKernel

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Energy of terms of the second moment; splitting; passage to cut Bessel functions. Size
function of a class of terms; open-cell mass fits under it. -/

open Subgroup ComplexOrder ENNReal Finset MeasureTheory Real

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type _} {S : Filling E 𝔰}
  [NormedAddCommGroup V] (A : S.Classes → S.GRes → S.Classes → V) (Ω : Set _) (T : Set ↥(S.G E))
  (Ω' : Set _)

/-- The sum, over c, c', s ∈ Ω and links Λ ∈ R, of the squared norms of the blocks over (c,s,c')
of the elements of T with link Λ. -/
noncomputable def linkEnergy [Side] (R : Set _) := ∑' (c) (c') (s : Ω') (Λ :
  R), ‖S.amplitudeSum (T ∩ link ⁻¹' {Λ.1}) c s.1 c'‖ₑ ^ 2

variable [StablyUnram E] [S.IsAdmissible] (U : Set ↥(S.G E)) {ε : ℝ}
  {A B : S.Classes → S.GRes → S.Classes → V} {Ω : Set _}

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) (c : S.Classes)
  (γ : ↥(S.G E)) (c' : S.Classes) (γ' : ↥(S.G E))

/-- For a class c, the function equal to the cutoff β_c on the set `Filling.boxedPoints` and zero
outside it. -/
noncomputable def boxCutoff := S.boxedPoints.indicator (S.classCutoff c)

/-- The weight β⁰_c(γ⁻¹y)·∏_v (Δ(y_v)/Δ((γ⁻¹y)_v))^(k+ϱ+1) of Schur's test, with β⁰ the boxed
cutoff `Filling.boxCutoff`, Δ = `frameVolume` and k = |κ|. -/
noncomputable def schurWeight y := S.boxCutoff c ((S.ratToInf γ)⁻¹ * y) * ∏ v, .ofReal
    ((frameVolume (y v) / frameVolume (((S.ratToInf γ)⁻¹ * y) v)) ^ (𝔰.k + 𝔰.n))

attribute [local instance] Side.cut

variable [StablyUnram E] {S : Filling E 𝔰} {c c' : S.Classes} {γ : ↥(S.G E)} {X : Type _}
  [MeasurableSpace X]

@[fun_prop] lemma measurable_boxCutoff [S.IsAdmissible] :
  Measurable (S.boxCutoff c) := by delta boxCutoff boxedPoints frameBox; measurability

@[fun_prop] lemma measurable_schurWeight [S.IsAdmissible] :
  Measurable (S.schurWeight c γ) := by fun_prop [schurWeight]

