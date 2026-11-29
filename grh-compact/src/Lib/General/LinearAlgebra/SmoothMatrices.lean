import Lib.General.LinearAlgebra.CommonEigenvectors

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: A twisted trace identity between commuting families transfers eigensystems. Double
counting of moves between weighted class sums gives proportional traces. Non-stationary phase:
uniform rapid Fourier decay with polynomial loss in a parameter. Smoothness of matrix operations and
exponential; global smooth extension of an analytic germ. -/

open Module End LinearMap Submodule
variable {V V' I I' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V'] {p : Submodule ℂ V} [FiniteDimensional ℂ p] {b}

open Set Finsupp MvPolynomial

open Complex Real SchwartzMap FourierTransform ContDiff MeasureTheory LineDeriv

open Matrix Norms.Elementwise NormedSpace
variable {X l m o N} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

/-- A map from a finite-dimensional real normed space to a real normed space that is analytic at
x agrees near x with a globally smooth map. -/
lemma exists_contDiff_eventuallyEq {Y} [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : X → Y} {x} (hf : ContDiffAt ℝ ω f x) : ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[nhds x]
    f := ((SmoothBumpFunction.nhds_basis_tsupport x).mem_iff.1 (hf.eventually nofun)).imp' _
    fun b h ↦ ⟨(contMDiff_of_tsupport fun _ y ↦ b.contMDiffAt.smul ((h.2 (by
    cat_disch)).contMDiffAt.of_le le_top)).contDiff, b.eventuallyEq_one.mono (by aesop)⟩

@[fun_prop] lemma contDiff_star : ContDiff ℝ N (starRingEnd ℂ) := (starL' ℝ).contDiff

@[fun_prop] lemma contDiff_matrix_mul [Fintype o] : ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ
    ↦ p.1 * p.2 := by unfold_projs; fun_prop [dotProduct]

@[fun_prop] lemma contDiff_conjTranspose : ContDiff ℝ N (@conjTranspose l m ℂ _) :=
  contDiff_pi' (by simp [contDiff_pi]; fun_prop)

@[fun_prop] lemma contDiff_matrix_exp : ContDiff ℝ N (NormedSpace.exp (𝔸 := Matrix m m ℂ)) :=
  open Norms.Operator in let e : (m → m → ℂ) ≃L[ℝ] Matrix m m ℂ := .refl ..
  (e.comp_contDiff_iff.1 ((AnalyticOnNhd.contDiff fun _ _ ↦ exp_analytic _).comp e.contDiff) :)
