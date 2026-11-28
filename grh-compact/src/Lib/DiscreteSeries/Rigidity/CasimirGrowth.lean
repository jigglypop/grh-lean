import Lib.DiscreteSeries.Rigidity.HighestVectors

/-! Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors. The statement here is for U(p,q) and parameters with large gaps, assumes no irreducibility,
and concludes with the matrix coefficient of the highest vector. The proof is a growth estimate for
the compact Casimir operator along the filtration, with explicit norm bounds. Source: R.
Parthasarathy, Classification of discrete series by minimal K-type, Represent. Theory 19 (2015)
167-185, Thm 1.1; earlier Hotta-Parthasarathy, Invent. Math. 26 (1974) 133-178; Schmid, Ann. of
Math. 102 (1975) 535-564; Vogan-Zuckerman, Compositio 53 (1984) Prop 6.1; Nelson, Analytic vectors,
Ann. of Math. 70 (1959) 572-615.

This file: Casimir bounds and linear growth of the Lie algebra action along the filtration. Compact
Casimir grows along the filtration, so the lowest K-type occurs once. -/

open Int Calc Complex ComplexOrder Finset Fintype GlModule InnerProductSpace Module Sgn Submodule

variable {n} [Fintype n] {H I} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] (ε : n →
  ℤˣ) (ρ : GlModule n H) (J : I → End ℂ H) {ν : n → ℤ} {l : HCParam ε} {x : H} {y s A} [hg :
  l.HasGap A]

/-- For finitely many endomorphisms J_i of H: some operator D commuting with all E_cd, ε_c =
ε_d, has Σ_i⟨J_i u, J_i v⟩ = ⟨u, Dv⟩ for all u, v. -/
def IsKInvariantForm := ∃ D, (∀ c d, ε c = ε d → Commute (ρ.E c d) D) ∧ ∀ u v, ∑ i, ⟪J i u,
  J i v⟫_ℂ = ⟪u, D v⟫_ℂ

variable {ε} {ρ : GlModule n H} {J : I → End ℂ H} {x : H} {y : _} {s : ℕ} {A : ℝ}

lemma IsKInvariantForm.sum_inner_casimirK (h : IsUnitaryCasimirGe l ρ) : IsKInvariantForm ε ρ J →
  ∀ u v, ∑ i, ⟪J i u, J i (ρ.casimirK ε v)⟫_ℂ = ∑ i, ∑ c, ∑ d with
  ε c = ε d, ⟪J i (ρ.E d c u), J i (ρ.E d c v)⟫_ℂ := fun ⟨D, k, i⟩ ↦ by
  simp [@sum_comm _ _ I, GlModule.casimir]; congr! 2; simp_all [h.1, ← (k ..).eq, ← D.mul_apply]

/-- Assume a gap, `IsUnitaryCasimirGe`, `IsKInvariantForm`, x K-highest, U ⊆ M_s finite-dimensional,
𝔨-stable. If β ≤ α·`HCParam.casimirKValue`(weight of wx) for words w of length ≤ s with wx not
orthogonal to some K-highest z ∈ U of that weight, then βΣ‖J_i y‖² ≤ α·ReΣ⟨J_i y, J_iΩ_K y⟩ on U. -/
lemma HCParam.IsKHighest.casimirK_bound_of_highest {J : I → End ℂ H} (hx : l.IsKHighest ρ ν x) (h :
  IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (α β : ℝ) {U} (hs : U ≤ ρ.filtration ε x s)
  [Module.Finite ℂ U] (hU : ∀ a b, ε a = ε b → U ∈ (ρ.E a b).invtSubmodule) (hJ :
  IsKInvariantForm ε ρ J) (hy : y ∈ U) (H : ∀ w, (∃ z ∈ U, l.IsKHighest ρ (wordWeight ν w)
  z ∧ ⟪ρ.word w x, z⟫_ℂ ≠ 0) → w.length ≤ s → β ≤ α * l.casimirKValue (wordWeight ν w)) :
  β * ∑ i, ‖J i y‖ ^ 2 ≤ α * re (∑ i, ⟪J i y, J i (ρ.casimirK ε y)⟫_ℂ) := hJ.elim fun D ⟨k, i⟩ ↦ by
  let A := α • D * ρ.casimirK ε - β • D
  let B := U.orthogonalProjectionOnto.1 ∘ₗ A.domRestrict U
  have S : B.IsSymmetric :=
    fun _ ↦ by simp [B, A, ← inner_conj_symm (D _), ← i, hJ.sum_inner_casimirK h]
  suffices B.IsPositive by simpa [B, A, ← i, sq] using this.re_inner_nonneg_right ⟨_, hy⟩
  simp [← B.posSemidef_toMatrix_iff (S.eigenvectorBasis rfl), S.toMatrix_eigenvectorBasis]; intro t
  obtain ⟨μ, z, ⟨u, f⟩, o, _, T⟩ := l.exists_highest_vector (U ⊓ Uᗮ.comap (A - ofReal _ • 1))
    ((S.hasEigenvalue_eigenvalues rfl t).imp bot_unique fun u ↦ by
    simpa [B, ← orthogonalProjectionOnto_eq_zero_iff] using ·.le (x := u))
    fun a b f y ↦ .imp (by tauto) fun t u v ↦ by simpa [A, h.1, ← End.mul_apply, (k ..).eq,
    f, ((k ..).mul_right (commute_E_casimirK ..)).eq] using t _ (hU b a f.symm v)
  have ⟨w, hw, e⟩ := not_forall₂.1 (inner_self_ne_zero.2 o <| hx.filtration_le_of_word_mem
    (innerSLFlip ℂ z).ker (by simp_all [h.1]) · (hs u))
  have p : l.IsKHighest ρ (wordWeight ν w) z := ⟨fun a ↦ by
    have := h.1 a a (ρ.word w x) z; simp_all [field, hx.E_word_eq_wordWeight_smul], T⟩
  nlinarith [H w (by tauto) hw, pow_pos (norm_pos_iff.2 o) 2, univ.sum_nonneg'
    (mul_self_nonneg ‖J · z‖), by simpa [A, p.casimirK_eq_smul, sq, ← i] using congr(re $(f z u))]

open Matrix.Norms.L2Operator in
/-- Let l have some gap, `IsUnitaryCasimirGe` hold, x be K-highest of weight ν, |ν_a| ≤ L. For y in
M_s (`GlModule.filtration`) and any matrix X: Xy ∈ M_{s+1} and ‖Xy‖ ≤ (n+1)⁴(L+1+s)‖X‖‖y‖, with ‖X‖
the operator norm. -/
lemma HCParam.IsKHighest.norm_apply_le_of_mem_filtration {L : ℕ} (hx : l.IsKHighest ρ ν x) (h :
  IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (hR : ∀ a, |ν a| ≤ L) (hy : y ∈ ρ.filtration ε x s) X :
  ρ X y ∈ ρ.filtration ε x (s + 1) ∧ ‖ρ X y‖ ≤ (card n + 1) ^ 4 * (L + 1 + s) * ‖X‖ * ‖y‖ := by
  have := hx.finite_filtration h
  have f := hx.casimirK_bound_of_highest h (-1) _ le_rfl (by grind [E_mem_filtration]) (J := ![1])
    ⟨1, by simp⟩ hy fun w _ _ ↦ antitone_mul_left (by simp) (cast_mono (sum_mono fun a ↦ by
    apply @mul_le_mul_of_natAbs_le _ _ (L + s) (L + s + card n) <;> grind [twoRho,
      hx.E_word_eq_wordWeight_smul w a]))
  simp [ρ.apply_eq_sum X, ← sum_product', sum_smul_mem, E_mem_filtration_succ hy] at *
  grw [← sq_le_sq₀ ?_ (by bound), norm_sum_le, norm_smul_le, norm_apply_le_l2_opNorm, ← mul_sum,
    mul_pow, sq_sum_le_card_mul_sum_sq,
    le_trans (a := ∑ _, _) ?_ (add_le_add_three f f (_root_.neg_le_neg
    (h.2 y)))] <;> simp [h.inner_casimir, sq, sum_filter, sum_prod_type_right, ← sum_add_distrib]
  grw [casimirValue, (sq_abs _).ge, cast_abs.ge, abs_twoRho_le, ← sub_nonneg]
  simp [sub_div, -sub_nonneg]; ring_nf; positivity
  congr! 2; split <;> simp_all [← cast_mul]

attribute [-simp] Module.End.ofNat_apply

attribute [local simp ←] ofReal_pow mul_sum

attribute [local simp] sum_prod_type E_mem_filtration Ring.lie_def add_mul mul_add mul_sub

