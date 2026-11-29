import Lib.DiscreteSeries.Rigidity.KernelFixes

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: Hilbert-Schmidt estimates, matrix logarithm and integrated Jacobi formula near the
identity. Lagrange's identity for the top coefficient, with weights at decreasing integer nodes.
Transport of the coefficient, its measure and product formula through a frame to U(J). -/

noncomputable section

open Matrix Finset Norms.Frobenius Complex intervalIntegral ComplexConjugate MatrixOrder WithLp
variable {n} [Fintype n] {ε h} {l : @HCParam n ε} {P X Y : Matrix n n ℂ} {ρ σ : ℝ}

/-- The complex diagonal matrix diag(w) of an integer vector w. -/
@[simp] abbrev intDiagonal (w : n → ℤ) := diagonal (w · : n → ℂ)

lemma frobenius_norm_sq_eq_sum : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp (disch := positivity) [frobenius_norm_def, ↓← Real.sqrt_eq_rpow]

lemma norm_trace_mul_le (a : ‖X‖ ≤ ρ := by rfl) (b : ‖Y‖ ≤ σ := by rfl) : ‖(X * Y).trace‖ ≤ ρ * σ :=
  ((innerSL ℂ (toLp 2 (toLp 2 <| Xᴴ ·))).le_of_opNorm_le_of_le (x := toLp ..)
  (by simpa using norm_star X ▸ a) b).trans' (by simp [↓X.trace_mul_comm, inner, trace, mul_apply])

lemma trace_star_mul_self_eq_norm_sq : (Xᴴ * X).trace = ↑(‖X‖ ^ 2) :=
  sum_comm.trans (by simp [frobenius_norm_sq_eq_sum, conj_mul'])

lemma frobenius_norm_mul_of_unitary (h : Xᴴ * X = 1) Y : ‖X * Y‖ = ‖Y‖ := by
  rw [← sq_eq_sq₀, ← ofReal_inj] <;> simp [↓← trace_star_mul_self_eq_norm_sq]; grind

lemma norm_smul_le_of_le_one (ρ : ℝ) (a : ‖X‖ ≤ σ) (h : 0 ≤ ρ ∧ ρ ≤ 1 := by grind) : ‖ρ • X‖ ≤
  σ := by grw [norm_smul_of_nonneg, h.2, a] <;> bound

lemma inv_one_add_bounds (h : ‖X‖ ≤ σ) (hσ : σ ≤ 2⁻¹ := by nlinarith) : ((1 + X).det ≠ 0 ∧ (1 + X) *
    (1 + X)⁻¹ = 1 ∧ (1 + X)⁻¹ * (1 + X) = 1) ∧ ‖(1 + X)⁻¹ - 1‖ ≤ 2 * σ := by
  let ⟨V, e⟩ := (add_left_surjective 1).exists.1 (IsUnit.exists_left_inv
    ⟨.oneSub _ (by simp; grind), sub_neg_eq_add _ X⟩)
  simp_all [inv_eq_left_inv e, ↓mul_nonsing_inv, det_ne_zero_of_left_inverse e, mul_add, add_mul,
    add_assoc, add_eq_zero_iff_neg_eq]
  grind [norm_neg, norm_add_le, norm_mul_le_of_le (refl ‖V‖) (h.trans hσ)]

/-- The matrix ∫₀¹ (1+sX)⁻¹X ds, the logarithm of 1+X for small X. -/
def logOneAdd (X : Matrix n n ℂ) := ∫ s in 0..1, (1 + s • X)⁻¹ * X

lemma trace_mul_logOneAdd (h : ‖X‖ ≤ 2⁻¹) D : let f s := trace (D * ((1 + s • X)⁻¹ * X))
  IntervalIntegrable f MeasureTheory.volume 0 1 ∧ ∫ s in 0..1, f s = (D * logOneAdd X).trace := by
  use ?_, (traceLinearMap .. ∘ₗ .mulLeft ℂ D).toContinuousLinearMap.intervalIntegral_comp_comm
    ?_ <;> apply ContinuousOn.intervalIntegrable <;> simp [Matrix.inv_def] <;> fun_prop
    (disch := grind [inv_one_add_bounds (norm_smul_le_of_le_one _ h _)])

variable (p) [@DecidablePred.{1} n p]

/-- The diagonal complex matrix with entry 1 at the indices satisfying the condition p and 0 at
the other indices. -/
def coordProj : Matrix n n ℂ := diagonal (if p · then 1 else 0)

open Polynomial Lagrange Real Calc MeasureTheory

/-- Lagrange weights: for integers x_0 > … > x_{M−1} there are reals c_k ≥ 1 with c_k² = (−1)^k
∏_{j≠k}(x_k−x_j) =
|∏_{j≠k}(x_k−x_j)| such that every real polynomial P of degree < M has X^{M−1}-coefficient
Σ_k (−1)^k P(x_k)/c_k². -/
lemma exists_lagrange_weights {M} {x : Fin M → ℤ} (hx : StrictAnti x) : ∃ c : _ → ℝ, (∀ k, 1 ≤ c k ∧
    c k ^ 2 = (-1) ^ k.1 * ∏ j ∈ univ.erase k, (x k - x j : ℝ)) ∧ ∀ P : ℝ[X], P.degree < M →
    P.coeff (M - 1) = ∑ k, (-1) ^ k.1 * (P.eval (x k : ℝ) / c k ^ 2) := ⟨_, (⟨·, by
  simpa [*, mul_div_mul_left, mul_div] using fun P ↦ coeff_eq_sum (s := univ)
    (Int.cast_injective.comp hx.injective).injOn⟩) fun k ↦ (⟨one_le_sqrt.2 ·, sq_sqrt (by grind)⟩)
    (mod_cast by erw [← compl_singleton, ← Ioi_disjUnion_Iio, prod_disjUnion, ← Fin.card_Iio,
    mul_left_comm, ← prod_neg]; simp [Order.one_le_iff_pos, prod_pos, hx.lt_iff_gt])⟩

variable {n : _} [Fintype n]

/-- A frame for the complex matrix J with signs ε: an invertible matrix p with pᴴJp = diag(ε). -/
class SignFrame (J ε : outParam _) where (p : GL n ℂ) (gram_eq : p.1ᴴ * J * p.1 = signMatrix ε)

variable {ε : _} {A J} {l : @HCParam n ε} [p : SignFrame J ε] [IsHermInvolution J]

/-- The isomorphism of topological groups U(J) → U(diag ε), g ↦ p⁻¹gp, for an invertible p with
p*Jp = diag(ε). -/
def frameEquiv : U J ≃ₜ* USign ε := .mk (U.conj _ p.2).symm

/-- The function g ↦ ψ_λ(p⁻¹gp) on U(J), for l = 2λ and a frame p with p*Jp = diag(ε). -/
def HCParam.psiInFrame (l : HCParam ε) (g : U J) := l.dsCoeff (frameEquiv g)

omit [IsHermInvolution J] in
@[fun_prop] lemma continuous_psiInFrame :
  Continuous l.psiInFrame := by fun_prop [HCParam.psiInFrame]

