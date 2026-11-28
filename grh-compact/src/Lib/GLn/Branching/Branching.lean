import Lib.GLn.Branching.BranchingVector
import Lib.General.LinearAlgebra.ExpSurjective

/-! Known result: Branching from GL(n+1) to GL(n) with multiplicity one. For one interlacing pair,
this file gives an integer matrix with an explicit norm bound, equivariant over every field of
characteristic 0, of which every unitarily equivariant map is a multiple. The matrix is shown to be
non-zero only inside the proof. Source: Goodman, Wallach 2009, Theorem 8.1.1; Zhelobenko, Compact
Lie Groups and their Representations, 1973, ch. X; Molev, Gelfand-Tsetlin bases for classical Lie
algebras, arXiv math/0211289.

Known result: Dual of a Weyl module by Jacobi's complementary minors, and the Cartan component. The
groups here are products of GL_n, and the duality and the Cartan map are integer matrices, isometric
and equivariant over fields of characteristic 0. The duality has an integral inverse, and the Cartan
map has an integral left inverse. Source: Fulton, Harris, Representation Theory, 1991, section 15.5;
Jantzen 2003; for Jacobi's identity, Grinberg, An Introduction to Algebraic Combinatorics, Thm
6.4.48.

This file: Extremal vector is cyclic; Schur's lemma for U(n) on Weyl modules. Dual of a Weyl module
by Jacobi complementary minors, as unimodular integral isometry. Multiplicity-one branching GL(n+1)
to GL(n) as an integral map with explicit norm bound. -/

open Finset ComplexOrder Equiv PolyRep Matrix MvPolynomial RingHom SetLike

variable {Φ} {K : Type} [Field K] [CharZero K] [Fintype Φ] {n} [∀ τ : Φ, Fintype (n τ)] {κ}
  (e : ∀ τ, n τ ≃ Fin (rankAt n τ))

/-- Over a field K of characteristic zero, two linear maps on coordinate vectors of weight κ
that agree on all S_κ(g)ev, g in ∏_τ GL(n_τ,K), with ev the evaluation vector at the
permutation array of the enumerations e, are equal. -/
lemma PolyRep.ext_schur_weylEval {M} [AddCommGroup M] [Module K M] {L L' : _ →ₗ[K] M} (h :
  ∀ (g : ∀ _, GL _ K) v, v = schur κ (g · |>.1) *ᵥ weylEval n κ (permArray e) → L v = L' v) : L =
  L' := ext_weylEval 1 fun y _ _ ↦ h
  (fun τ ↦ ((isUnit_submatrix_equiv (rowPos n τ).symm (e τ).symm).1 (by simp_all [detPow, minor,
  det_apply, isUnit_iff_isUnit_det, prod_eq_zero_iff])).unit) _ (schur_squarePart_mulVec ..).symm

/-- Schur's lemma: a complex matrix commuting with the Schur matrix S_κ(g) for every tuple g of
unitary matrices g_τ is scalar.

Known result: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n). -/
lemma scalar_of_commute_schur {T} (h : ∀ g : ∀ τ, Matrix (n τ) _ ℂ, (∀ τ, (g τ)ᴴ * g τ = 1) →
  Commute T (schur κ g)) : T ∈ Set.range (scalar _) := by
  let v : _ → ℂ := weylEval n κ (permArray (rowPos n)); have H g i := by
    simpa +contextual [Ring.lie_def, ↓map_mulVec, Matrix.map_sub, (h ..).eq, Function.comp_def,
      ← mulVec_mulVec] using
      zariski_dense_unitary (n := n) g ((⁅schur κ (genericMatrixAt ℂ n), T.map C⁆ *ᵥ C ∘ v) i)
  have p i :=
    map_nablaBasis_eq_mul_weylEval (rowPos n) i (fockPairing ℂ (toPoly n κ (T *ᵥ v))) fun k τ a ↦ by
    have := (toPoly_injective (by simp [v, rowSubst_weylKernel_permArray]; rfl) : schur κ (fun σ ↦
      diagonal (if σ = τ ∧ · ≍ a then 2 else 1)) *ᵥ v = (_ : ℂ) • v) ▸ congr(‖$(H _ i)‖)
    simp_all [schur_diagonal, ite_and]
  use ?_, toLin'.injective (ext_schur_weylEval (rowPos n) (by
    simp_all [← funext (H _), -mulVec_mulVec, ← mulVec_smul, v, ← toPoly_weylEval, mul_assoc]
    rw [funext p]; tauto))

section

attribute [local simp] Fin.val_inj filter_eq' prod_eq_zero_iff squarePart schur_squarePart_mulVec
  transpose_map transpose_nonsing_inv eq_inv_smul_iff ite_and minor mul_pow weylRep smul_smul

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ : Φ, Fintype (n τ)] {κ κ' : Φ → ℕ → ℕ}
  (e e' : ∀ τ, n τ ≃ Fin (rankAt n τ)) (he : e' = (e · |>.trans Fin.revPerm))
  (hκ : ∀ τ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))

include he hκ

/-- Let e' be the reversal of the enumerations e, and κ'_τ(h) = κ_τ(|n_τ|−h) for 1 ≤ h < |n_τ|.
Some integer matrix J satisfies J·S_κ(g)·ev_{e'} = ∏_τ det(g_τ)^{Σ_{1≤h<|n_τ|}
κ'_τ(h)}·S_κ'(g^{−T})·ev_e over every commutative ring, for all invertible g; ev_e is
evaluation at the permutation array of e. -/
lemma PolyRep.exists_int_duality_matrix : ∃ J, ∀ R [CommRing R] g, (∀ τ, @IsUnit R _ (g τ).det) →
  map J Int.cast *ᵥ schur κ g *ᵥ weylEval n _ (permArray e') = (∏ τ, (g τ).det ^ diagramWeight
  (rankAt n) κ' (τ, 0)) • (schur κ' fun τ ↦ (g⁻¹ τ)ᵀ) *ᵥ weylEval n _ (permArray e) := by
  let ρ {τ} {h : Fin _} := (Perm.sumCongr 1 Fin.revPerm).trans (finSumFinEquiv.trans
    ((finCongr (Nat.add_sub_of_le h.is_le')).trans (e τ).symm))
  choose π q using fun {τ h} ↦ Perm.exists_smul_eq_embedding (.trans .inl (@ρ τ h).toEmbedding)
  let D {τ h} I := (π I).sign • minor ℤ (Sigma.mk τ ∘ @π τ h I ∘ @ρ τ h ∘ .inr)
  constructor; intro R _ g _; ext i
  have p p : (@squarePart _ R n _ p).Surjective :=
    (⟨fun (a, k) ↦ ∑ b with p _ b = k, · _ a.2 b, by bound⟩)
  obtain ⟨⟨y, w⟩, ⟨z, hz⟩, M⟩ := p e' g, p e fun τ ↦ (g⁻¹ τ)ᵀ, (flip cast (by repeat apply_rules
    [prod_mem_graded, pow_mem_graded, zsmul_mem, minor_mem_nabla] <;> intros) congr(_ ∈ nabla _ _ (∑
    _, $((sum_equiv (.neg _) (by simp) (by rintro ⟨⟨⟩⟩ <;> simp [*, Fin.neg_def])).trans (sum_range
    _).symm))) : ∏ τ, ∏ h, ∏ j, D ⟨_, tableau_col_injective i τ h j⟩ ^ min 1 ↑h ∈ nablaFam ℤ n κ)
  have H τ h I : aeval y (@D τ h I) = (g τ).det * aeval z (minor R (⟨τ, I ·⟩)) := by
    convert congr((π I).sign * $((((squarePart e z τ).submatrix I ρ).fromRows
      (fromCols 0 1)).det_mul_comm (((g τ)ᵀ.submatrix _root_.id (π I)).submatrix ρ ρ))) using 1
    rw [(?_ : _ * _ = fromBlocks 1 0 _ _ᵀ)]
    any_goals rw [det_mul, det_submatrix_equiv_self, ← (submatrix _ I _).fromCols_toCols]
    any_goals simp [D, -squarePart, det_permute', ← zsmul_eq_mul, AlgHom.map_det, -fromCols_toCols]
    any_goals ext ⟨⟩ ⟨⟩ <;> simp [*, -squarePart, -q, ← DFunLike.congr_fun (q I)] <;> rfl
    all_goals congr 2 with; simp [ρ, mul_apply, ← w, *] <;> grind
  convert congr(aeval y $(sum_coords_nablaBasis M)); simp [← w, aeval_def, ← eval_map]; rfl
  simp [↓← hz, nablaBasis, tableauPoly, H, weylEval, ↓prod_pow_eq_pow_sum, diagramWeight,
    Finsupp.single_apply, sum_range]
  congr with <;> congr with ⟨⟨⟩⟩ <;> simp

/-- Duality: for e' reversing the enumerations e and κ'_τ(h) = κ_τ(|n_τ|−h), 1≤h<|n_τ|, some
unimodular integer matrix J has JᵀG_κJ = G_κ' and, over characteristic zero fields, J ev_e =
ev_e' and S_κ(g^{−T})J = ∏det(g_τ)^{−Σ_{1≤i<|n_τ|}κ_τ(i)}·J·S_κ'(g) for invertible g.

Known result: Dual of a Weyl module by Jacobi's complementary minors; Cartan component. -/
lemma exists_dual_isometry : ∃ (J : Matrix ..) (J' :
  Matrix (WeylIndexFam n κ') (WeylIndexFam n κ) ℤ), J * J' = 1 ∧ J' * J = 1 ∧
  Jᵀ * weylGram n κ * J = weylGram n κ' ∧ ∀ R [Field R] [CharZero R], let j := J.map (@Int.cast R _)
  j *ᵥ weylEval n _ (permArray e) = weylEval n κ (permArray e') ∧ ∀ g : ∀ τ, GL (n τ) R, schur κ
    (fun τ ↦ (g τ)⁻¹.1ᵀ) * j = j * weylRep κ' (fun τ ↦ -(Ico 1 (rankAt n τ)).sum (κ τ ·)) g := by
  simp [← (map_injective (algebraMap _ ℂ).injective_int).eq_iff, -algebraMap_int_eq, -Nat.cast_sum]
  refine (exists_int_duality_matrix _ _ he hκ).elim fun K _ ↦ (exists_int_duality_matrix e' e
    (by bound) (by grind)).imp fun J H ↦ ⟨K, toLin'.injective (ext_schur_weylEval e' ?_),
    toLin'.injective (ext_schur_weylEval e ?_), (fun A ↦ ⟨?_, A⟩) fun R ↦ ⟨by simpa using H R 1,
    fun _ ↦ toLin'.injective (ext_schur_weylEval e ?_)⟩⟩ <;> simp +contextual [*, -he,
    sum_Ico_reflect, diagramWeight_apply, ← Ico_add_one_left_eq_Ioo, Units.smul_def]
  refine weylGram_posDef.isUnit.dvd.elim fun T q ↦ q.trans ?_
  obtain ⟨_, rfl⟩ := scalar_of_commute_schur (T := T) fun g h ↦
    weylGram_posDef.isUnit.mul_left_cancel (by simp [← q, weylGram_mul_schur,
    det_ne_zero_of_left_inverse (h _), ← transpose_mul, ← fun (g h : ∀ _, _) ↦ by
                     simpa using (A ℂ).2 fun τ ↦ .mk'' (g τ) (h τ), Units.smul_def,
                     Matrix.mul_assoc _ _ (schur _ _), ← Matrix.mul_assoc, mul_assoc])
  simp [← by simpa [← mulVec_mulVec, ← toBilin'_comp, toBilin'_apply', A, eval_weylKernel_permArray]
    using congr((toBilin' $q).toQuadraticMap (weylEval _ _ (permArray e)))]

end

attribute [local simp ←] Equiv.eq_symm_apply mul_sum coe_weylNormSq rowSubst_branchVector
  diagonal.eq_1 mulVec_mulVec
  submatrix_map vecMul_vecMul coe_eval₂Hom coeff_map eval₂_comp monomial_sum_one weylEval.eq_1

attribute [local simp] Fin.top_eq_last prod_eq_zero_iff Function.comp_def blockScalar.eq_unfold
  squarePart eval_toPoly nablaCombination_weylGramOver_mulVec weylNormSq_weylEval_permArray
  BlockTriangular fromBlocks_transpose mulVec_transpose Matrix.mul_assoc smul_vecMul vecMul_smul
  vecMul_sub aeval_def map_det map_dotProduct map_matrix_mul map_mulVec Units.smul_def permArray
  weylGram_mul_schur diagramWeight_add minor mul_assoc weylRep _root_.zpow_add

variable {n N : Φ → _} [∀ τ, Fintype (n τ)] [∀ τ, Fintype (N τ)] (ι : ∀ τ, n τ ⊕ Unit ≃ N τ) {κ κ₀ :
  Φ → ℕ → ℕ} (e₀ e : Φ → ℤ) (A : Matrix (WeylIndexFam n κ₀) (WeylIndexFam N κ) ℂ) {γ κ' : Φ → ℕ → ℕ}

/-- The property of A that every complex matrix T with Tρ_{κ,e}(diag(g,1)) = ρ_{κ₀,e₀}(g)T for
all tuples g of unitary matrices (ρ = `weylRep`) is a scalar multiple of A. -/
def SpansBranchingMaps := ∀ T, (∀ g : ∀ _, GL _ ℂ, (∀ τ, (g τ).1ᴴ * (g τ).1 = 1) → ∃ x,
    (∀ τ, (x τ).1 = blockScalar ι (g · |>.1) 1 τ) ∧ T * weylRep κ e x = weylRep κ₀ e₀ g * T) →
  ∃ a : ℂ, T = a • A

open Norms.L2Operator

/-- Branching from rank n+1 to n = |n_τ|: let κ = γ+κ', κ₀(h) = κ'(h)+γ(h+1) for 0<h<n, e₀ =
e+κ'(n), κ'(i) = 0 for i<q. Some integer matrix br satisfies `SpansBranchingMaps`,
br·ρ_{κ,e}(diag(g,s)) = ∏_τ s_τ^{e_τ+∑_{1≤h≤n}γ_τ(h)}·ρ_{κ₀,e₀}(g)·br over fields of
characteristic 0, and ‖br‖ ≤ L^{3L} in Gram norms whenever L ≥ ∑_τ∑_{q≤h<n} hκ₀(h).

Known result: Branching from GL(n+1) to GL(n) with multiplicity one. -/
axiom exists_branching_matrix
    {Φ : Type} [Fintype Φ] {n : Φ → Type} {N : Φ → Type} [(τ : Φ) → Fintype (n τ)] [(τ : Φ) → Fintype (N τ)] (ι : (τ : Φ) → n τ ⊕ Unit ≃ N τ) {κ : Φ → ℕ → ℕ} {γ : Φ → ℕ → ℕ} {κ' : Φ → ℕ → ℕ} (κ₀ : Φ → ℕ → ℕ) (q : ℕ) (e e₀ : Φ → ℤ) (k : γ + κ' = κ) (h₀ : ∀ τ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1)) (hq : ∀ τ, ∀ i < q, κ' τ i = 0) (h₁ : ∀ τ, e₀ τ = e τ + κ' τ (rankAt n τ)) : ∃ br : Matrix (WeylIndexFam n κ₀) (WeylIndexFam N κ) ℤ,
  (∀ R [Field R] [CharZero R] g (s : Φ → Rˣ) x, (∀ τ, (x τ).1 = blockScalar ι
  (g · |>.1) (s · |>.1) τ) → br.map (@Int.cast R _) * weylRep κ e x = (∏ τ,
  s τ ^ (diagramWeight (rankAt N) γ (τ, 0) + e τ)) • (weylRep κ₀ e₀ g * br.map (@Int.cast R _))) ∧
  (∀ L, ∑ τ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L → ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤
  ((L ^ L) ^ 3) ^ 2 * weylNormSq ξ) ∧ SpansBranchingMaps ι e₀ e (br.map (↑))
