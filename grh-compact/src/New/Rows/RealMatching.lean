import New.Rows.StackedDeterminants

/-! Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).

This file: Real-place matching of determinant polynomials via invariant functionals on Fock
space. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section


open NumberField Finset Matrix MvPolynomial Sum Fintype Function Prod Real ComplexOrder
variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [Fintype m] [Fintype a]
  [Fintype b] [Fintype p] [Fintype l] (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ, Fintype (ι τ)] {γ} (hγ : γ = fun τ ↦ (card l - card (ι τ) : ℤ))
  (τ : InfinitePlace E) (η : ∀ τ, ι τ → _)

/-- For a bijection f : p ⊕ l ≃ b, the sign function on b equal to +1 on the image of p and −1
on the image of l. -/
abbrev blockSigns : b → ℤˣ := (1 ⊕ᵥ -1) ∘ f.symm

/-- The homomorphism, place by place, from the archimedean definite unitary group on m to that
of signs `blockSigns` j, acting on the positive block and trivially on the negative block. -/
@[simps!] def posBlockEmb : GInf E (1 : m → _) →* GInf E (blockSigns j) :=
  ((U.reindex j (by simp [signMatrix])).toMonoidHom.comp (U.inl 1 (-1))).compLeft _

omit [NumberField E] in
lemma posBlockEmb_spec k : (posBlockEmb j k τ)⁻¹.1.1 = posBlockEmb j k⁻¹ τ ∧ ↑(posBlockEmb j k τ) ∈
  blockDiagAlg (blockSigns j) ∧ principalMinor (posBlockEmb j k τ) (blockSigns j · = 1) =
  (k τ).1.1.det ∧ principalMinor (posBlockEmb j k τ) (blockSigns j · = -1) = 1 := by
  simp [mem_blockDiagAlg, reindex_equiv j, ← principalMinor_submatrix j, principalMinor_fromBlocks]

@[simp↓] lemma card_neg_blockSigns : card {i // blockSigns f i = -1} = card l := by
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]

/-- The polynomial ∏_τ (determinant of the negative-negative variable block)^{d_τ+|n|−2|l|} ·
∏_{τ,k} det(η_{τk} y_τ), with d_τ = |ι_τ| and y_τ the positive-positive variable block. -/
def matchedPoly := (∏ τ, letterMinor τ (j ∘ inr) (f ∘ inr) ^
  (card (ι τ) + card n - 2 * card l)) * pairedDetProd (X ⟨·, j <| inl ·, f <| inl ·⟩) η

include hγ
attribute [local simp↓] mul_pow prod_ne_zero_iff posBlockEmb_spec diagTorus matchedPoly
  pairedDetProd stackedDetProd fst_prod snd_prod fst_sum C_mul' snd_sum smul_smul diagonal_apply
  AlgHom.map_det realPairWeil_polyVector Nat.card_eq_fintype_card val_posBlockEmb_apply_coe
  letterMinor injective_id inl_injective bind₁_bind₁ smul_pow prod_smul prod_pair _root_.funext_iff
