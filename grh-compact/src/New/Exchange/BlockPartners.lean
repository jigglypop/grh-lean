import Lib.Weil.GaussSum.ShearInvariance

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).

This file: Sections over cosets; matched pairs are GL-stable and determined by one side. Block
determinant functions on the open cell are partners, by Jacobi's complementary minors. -/

noncomputable section

open Matrix schwartzBruhat SemilocalField Classical Finsupp MatMul MulChar Function
variable {F : Type} [SemilocalField F] {a b n : Type} [Fintype a] [Fintype b] [Fintype n] (χ :
  MulChar F ℂ) (e : b ⊕ a ≃ n) (y : Matrix n b F)

/-- For any function f, the functions Φ(x₁ x₂) = χ⁻¹(det x₂)f(x₂⁻¹x₁) and Ψ(y₁; y₂) = χ⁻¹(det
y₁)f(−y₂y₁⁻¹), with blocks cut by e and x₂, y₁ square, are partners for χ over R
(`IsPartner`). -/
lemma partner_block {n a b R} [Fintype n] [Fintype a] [Fintype b] [CommRing R] (e : b ⊕ a ≃
    n) (χ : MulChar R ℂ) (f : _ → ℂ) : IsPartner ⊤ e χ (fun x ↦ let x := x.submatrix id e
  χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁)) fun y ↦ let y := y.submatrix e id
  χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹)) := by
  use fun x h ↦ let x := x.submatrix id e; ⟨reindexGL e (.mk'' (fromBlocks 1 0 x.toCols₁ x.toCols₂)
    ?_)⁻¹, ?_⟩, fun y h ↦ let y := y.submatrix e id; ⟨reindexGL e (.mk'' (y.toRows₁.fromBlocks 0
    y.toRows₂ 1) ?_), ?_⟩, (reindex_equiv (reindexGL e)).1.2 fun k ↦ ?_
  any_goals simp_all +zetaDelta [apply_eq_zero_iff, mem_intGL, ← ext_iff, reindex_equiv e,
    ← comp_assoc]
  rcases (det_fromRows_invLastRows (.refl _) k (fromCols 1 0)).symm,
    invLastRows_mul_firstCols (.refl _) k
  rw [← (invLastRows _ k).fromCols_toCols, ← (firstCols _ k).fromRows_toRows] at *
  simp_all [-fromCols_toCols, -fromRows_toRows, inv_apply_eq_inv', apply_eq_zero_iff, mul_assoc,
    or_iff_not_imp_right, invLastRows, firstCols, add_eq_zero_iff_eq_neg']
  exact (nonsing_inv_mul_cancel_left _ (toRows₂ _) · ▸ by simp [*])
