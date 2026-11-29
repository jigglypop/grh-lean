import Lib.Weil.DualPair.KernelDecay

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Operator norm of block diagonal matrices; block embeddings are proper maps. Rapid decay
of theta kernels for data mod m supported on full-rank matrices. -/

open Matrix Norms.L2Operator Function IsLocalRing Space
variable {n m : Type _} [Fintype n] [Fintype m] {ε : n → _} {ε' : m → _}

@[simp] lemma norm_fromBlocks x b : ‖@fromBlocks n m n m ℂ x 0 0 b‖ = ‖x‖ ⊔ ‖b‖ := by
  apply NonUnitalStarAlgHom.norm_map ({toFun := (fromBlocks · 0 0).uncurry, ..} :
    _ →⋆ₙₐ[ℂ] _) _ (x, b) <;> aesop_cat

@[fun_prop] lemma isProperMap_inl : IsProperMap (U.inl ε ε') := isProperMap_of_comp_of_t2 (g :=
  (·.1.1.onFun .inl)) (by simp [continuous_U_iff_matrix]; fun_prop) (by fun_prop)
  isClosedEmbedding_U.isProperMap

section

variable {E n n' : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {𝔪 : Modulus E}

/-- For a place w dividing 𝔪, the reduction map from O_E/𝔪 to the residue field at w. -/
noncomputable def modulusResidue (𝔪 : Modulus E) {w} (h : w ∈ 𝔪.places) :
    𝔪.ResRing →+* ResField w := Ideal.Quotient.lift _ _ (algebraMap_ResField_eq_zero.2 ∘ @h ·)

@[simp] lemma modulusResidue_reduction (𝔪 : Modulus E) {w} h x :
  modulusResidue 𝔪 h (𝔪.reduction x) = reduceAt w x := 𝔪.apply_reduction_eq_of_algebraMap x

end

variable {E n n' : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

lemma Space.height_sum_le g h : (S.sum T).height (.sum (g, h)) ≤ S.height g * T.height h := by
  simp [height, field, firstMinimum_pos, inf_le_firstMinimum_sum.trans']

