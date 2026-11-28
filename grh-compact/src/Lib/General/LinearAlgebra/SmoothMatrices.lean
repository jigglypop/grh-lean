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

/-- If the images of p : κ → ι and q : κ' → ι cover ι, every complex polynomial in the variables
ι is a sum of products of a polynomial in the variables p(κ) with one in the variables
q(κ'). -/
lemma mem_rename_range_mul {ι κ κ'} (p : κ → ι) (q : κ' → ι) (h : ∀ i, i ∈ Set.range p ∪ Set.range
  q) P : P ∈ (rename p).range.toSubmodule * (rename (R := ℂ) q).range.toSubmodule := by
  simp_rw [rename_eq_aeval, aeval_range]
  simp [← Algebra.adjoin_union_coe_submodule, Set.range_comp, ← image_union, eq_univ_of_forall h]

open Complex Real SchwartzMap FourierTransform ContDiff MeasureTheory LineDeriv

open Matrix Norms.Elementwise NormedSpace
variable {X l m o N} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

@[fun_prop] lemma contDiff_star : ContDiff ℝ N (starRingEnd ℂ) := (starL' ℝ).contDiff

@[fun_prop] lemma contDiff_matrix_mul [Fintype o] : ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ
    ↦ p.1 * p.2 := by unfold_projs; fun_prop [dotProduct]

@[fun_prop] lemma contDiff_conjTranspose : ContDiff ℝ N (@conjTranspose l m ℂ _) :=
  contDiff_pi' (by simp [contDiff_pi]; fun_prop)

@[fun_prop] lemma contDiff_matrix_exp : ContDiff ℝ N (NormedSpace.exp (𝔸 := Matrix m m ℂ)) :=
  open Norms.Operator in let e : (m → m → ℂ) ≃L[ℝ] Matrix m m ℂ := .refl ..
  (e.comp_contDiff_iff.1 ((AnalyticOnNhd.contDiff fun _ _ ↦ exp_analytic _).comp e.contDiff) :)
