import Lib.Adelic.Witt.MaximalCompact

/-! General lemmas of commutative and general algebra (textbook or folklore).

Set-up used by: Adeles of a number field: base change, discreteness and compact quotient, modulus.

This file: Integral finite adeles of a CM field with 5040th roots of unity: adelic-ring axioms.
Adelic index of a field element equals its absolute norm (product formula). Saturation, indices,
discriminant of an orthogonal complement in a unimodular adelic lattice. -/

open AddSubgroup Fintype MatMul Matrix Submodule

instance isAdelic_Ô {E} [Field E] [NumberField E] [NumberField.IsCMField E] [StablyUnram E] :
    IsAdelic (Ô E) :=
  ⟨⟨isOpen_Ô, isCompact_Ô⟩, isValuationPair_Ohat, StablyUnram.exists_i_c₀.elim fun i ⟨τ, _⟩ ↦
  ⟨_, coe_mem_Ô i, _, coe_mem_Ô τ, by simp; norm_cast; grind⟩, _, by simp, star_normNegOne_mul_self⟩

variable {E} [Field E] [NumberField E] {A} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [Fintype ρ] {M D K K'} {H J : Matrix π π A}
  {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

@[simp] lemma genIndex_algebraMap (x : E) : genIndex (x : 𝔸f E) = |↑(Algebra.norm ℚ x)| := by
  by_cases x = 0; simp_all [genIndex.map_nonunit]
  simpa using! genIndex_eq_inv_finIdeleAbs (principalIdele (.mk0 x ‹_›))

lemma genIndex_natCast [NumberField.IsCMField E]
    (k : ℕ) : genIndex (k : 𝔸f E) = (k ^ numInfPlaces E) ^ 2 := by
  simpa [Algebra.norm_natCast, finrank_eq_two_mul_card_infinitePlace, pow_mul'] using
    genIndex_algebraMap (k : E)

attribute [local grind _=_] conjTranspose_mul Matrix.mul_assoc

attribute [local simp] IsIntMatrix fromBlocks_add neg_mulVec sub_eq_add_neg

variable [Fintype σ] [Fintype τ] [StarRing A] [TopologicalSpace A]
  [ad : IsAdelic R] {l : Matrix τ π A}
