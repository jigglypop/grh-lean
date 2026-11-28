import Lib.DiscreteSeries.Character.LaurentAlternants
import Lib.GLn.SchurModule.SchurOrthogonality

/-! Known result: Weyl character and dimension formulas for U(n) and products of unitary groups. The
character formula is stated for Schur modules of products of general linear groups at elements with
distinct eigenvalues, then carried by Schur's lemma to characters of U(p)×U(q) defined as means of
products of principal minors. The dimension is obtained as a limit at 1. Source: H. Weyl, The
Classical Groups (1939), ch. VII; Fulton and Harris, Representation Theory (1991), Lectures 24-25.

Part of: Discrete series character on the compact Cartan by orbital integrals; formal degree (known
result; see Lib.DiscreteSeries.Character.FormalDegree).

This file: Weyl character and denominator formulas for U(p)×U(q); conjugacy into the torus. K-type
multiplicities of discrete series: integer, one at lowest type, supported in cone. -/

open Finset Complex Equiv HCParam Matrix
variable {n} [Fintype n] {ε} {l ν : @HCParam n ε} (k : maxCompactU ε)

/-- The continuous class function χ_ν(g) = c_ν⁻¹ ∫_K m_ν(y⁻¹gy) dy on K = U(diag ε) ∩ U(n), with
c_ν = ∫_K |m_ν|². -/
noncomputable def HCParam.kTypeChar (ν : HCParam ε) : C(maxCompactU ε, ℂ) := ⟨fun g ↦
  (∫ y, weightMinors ν (y⁻¹ * g * y).1 ∂haarK ε) /
  ν.kTypeNormSq, (haarK ε).restrict_univ ▸ (continuous_parametric_integral_of_continuous
  (by fun_prop (disch := simp)) isCompact_univ).div_const _⟩

attribute [local simp] kTypeChar BlockTriangular blockDiagonal'_apply toBilin'_apply'
  toSquareBlock_def Orbital.torusEval Units.smul_def blockHom mem_maxCompactU mem_blockDiagAlg
  weylRep diagTorus zpow_add₀

lemma Orbital.exists_maxCompactU_of_blocks [DecidableEq ℤˣ] (g : ∀ _, Matrix _ _ ℂ) (h : ∀ τ,
  (g τ)ᴴ * g τ = 1) : let e := sigmaFiberEquiv ε
  ∃ y : maxCompactU ε, y = reindex e e (blockDiagonal' g) ∧ y.1.1.1.toSquareBlock ε = g := by
  intro e; set y := reindex e e _; have m : y ∈ blockDiagAlg ε := by aesop
  use ⟨U.of IsHermInvolution.isUnit y ?_, mem_maxCompactU.2 m⟩, rfl,
    (by aesop : (y.submatrix e e).blockDiag' = _)
  simp [↓Commute.right_comm (m _ rfl), y, ← blockDiagonal'_mul, h, ← Pi.one_def]

/-- Weyl's character formula for K. For l injective, ν K-dominant for the order −l, χ_ν =
`HCParam.kTypeChar` on the diagonal torus is a Laurent polynomial and ∏(x_a−x_b)·χ_ν(x) = Σ_{w∈W_K}
sgn(w) x^{(ν+δ)∘w}; product over ε_a = ε_b, l_b < l_a, δ_a counting such b.

Known result: Weyl character and dimension formulas for U(n) and products of unitary groups. -/
lemma Orbital.weyl_character_kTypeChar (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
  (∃ P, ∀ x, ν.kTypeChar (diagTorusK x) = torusEval x P) ∧ ∀ x, torusEval x (l.rootProd Eq) *
  ν.kTypeChar (diagTorusK x) = torusEval x (alternant ε (ν + l.lowerCount Eq)) := by
  let := Classical.decEq ℤˣ; let m τ := {i // ε i = τ}
  choose q hq using (exists_equiv_fin_lt_iff (n := m ·) hl.injOn.injective)
  let p τ := (q τ).symm.trans Fin.revPerm
  let g τ := ((List.ofFn (ν <| q τ ·.rev)).getD · 0)
  let κ τ k := (g τ (k - 1) - g τ k).toNat; let e τ := g τ 0 - diagramWeight (rankAt m) κ (τ, 0)
  have h τ : ∀ i, ν i.1 = e τ + diagramWeight (rankAt m) κ (τ, p τ i) :=
    (reindex_equiv (p τ).symm).1.2 fun ⟨k, o⟩ ↦ by
    simp [p, IsKDominant] at *
    induction k with grind [hq τ (.rev ⟨_, o⟩) (.rev ⟨_ - 1, tsub_lt_of_lt o⟩)]
  let b : maxCompactU ε →* ∀ τ, GL (m τ) ℂ := .pi (blockHom ε · |>.comp (.mk' (⟨·,
    fun _ ↦ by aesop⟩) (by tauto))); let R := (weylRep κ e).comp b
  have ⟨v, w, M⟩ : ∃ v w, ∀ k, w ⬝ᵥ R k *ᵥ v = weightMinors ν k := ⟨_, _, fun k ↦ by
    erw [← dotProduct_mulVec (weylEval m κ _), weylRep_coeff_eq_prod_weightMinors p,
      weightMinors_eq_det_zpow_mul_prod (by simp) _ _ (neg_sum_abs_le_and_le_sum_abs _)]
    simp_rw [← h, weightMinors_eq_det_zpow_mul_prod (b k _).det_ne_zero _ _
      (neg_sum_abs_le_and_le_sum_abs ν ·), principalMinor_eq_det]
    rw [prod_mul_distrib, prod_zpow, prod_comm]; clear * -
    congr! <;> rw [BlockTriangular.det_fintype (b := ε)] <;> aesop (add 1% congr)⟩
  have : Continuous (R ·) := by
    simp [R, b]; fun_prop (disch := try exact (.inl <| b · _ |>.det_ne_zero))
  have ⟨B, hB, hL⟩ := exists_intertwining_mean (haarK ε) R R (vecMulVec v w)
  obtain ⟨a, d, z, ⟨⟩⟩ := fun k ↦ hL (traceLinearMap .. ∘ₗ .mulRight ℂ (R k)), hL ((toBilin'.1.flip
    w).flip v), scalar_of_commute_schur
    (exists_maxCompactU_of_blocks · · |>.elim fun y e ↦ by simpa [R, ← e] using! hB y)
  simp [mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, ← dotProduct_mulVec, ← map_mul,
    weightMinors_unitary_inv, M, dotProduct_comm (_ *ᵥ _), conj_mul',
    ← smul_one_eq_diagonal, by simpa using M 1, -mem_maxCompactU] at a d
  simp [a, ← (mod_cast d : ν.kTypeNormSq = z), ne_of_gt, R, b, diagonal_apply, Subtype.val_inj,
    ← diagonal.eq_1, ← prod_zpow, -UnitsInt.univ, rootProd, ↓torusEval_alternant]
  use ⟨∑ i : WeylIndexFam m κ, ∏ τ, ∏ a, .single (Pi.single a.1
    (e τ + tableauWeight i τ a)) 1, by simp [mul_sum, schur_diagonal, -UnitsInt.univ]⟩, fun x ↦ ?_
  have F τ j : ({b | τ = _ ∧ l b < l (q τ j)} : Finset n) = (Iio j).map (q τ).asEmbedding :=
    ext (by simp [← hq, reindex_equiv (q τ).symm, m]; tauto)
  rw [← Fintype.prod_fiberwise ε, Fintype.prod_congr, mul_rotate', weyl_character q,
    ← prod_mul_distrib, BlockTriangular.det_fintype (by simp; order)]; simp_rw
    [det_classical, ← fun τ ↦ det_submatrix_equiv_self (R := ℂ) (q τ), reindex_equiv (q _),
    ← det_mul_column]
  rcongr; simp [(q _ _).2, lowerCount, F, h, pow_add, p, field]
  simpa [reindex_equiv (q _), (q _ _).2, F, m, (det_classical _).symm.trans (det_vandermonde _)]
    using fun _ ↦ prod_comm' (by simp)

/-- Weyl's denominator formula for K: for l injective, the product of x_a − x_b over ε_a = ε_b,
l_b < l_a, is the sum of sgn(w) x^{δ∘w} over permutations w preserving ε, where δ_a counts
such b. -/
lemma Orbital.weyl_denominator (h : l.Injective) : l.rootProd Eq = alternant ε (l.lowerCount Eq) :=
  eq_of_torusEval_eq (by simpa [kTypeNormSq, Pi.zero_def, ↓zero_add] using
  (weyl_character_kTypeChar h (ν := 0) (by tauto)).2)

open ComplexConjugate GlModule InnerProductSpace MeasureTheory Norms.L2Operator

attribute [local simp] IsKHighest inner_sub_left mul_assoc ne_of_gt rep_apply_apply

variable {n : Type} [Fintype n] {ε : _} {ν : @HCParam n ε} {A} {l : HCParam ε}

lemma Orbital.integral_mul_conj_kTypeChar {f : maxCompactU ε → _} (hf :
  Continuous f := by fun_prop) : ∫ k, f k * conj (ν.kTypeChar k) ∂haarK ε = ∫ y, (∫ k, conj
  (weightMinors ν k.1) * f (y * k * y⁻¹) ∂haarK ε) / ν.kTypeNormSq ∂haarK ε := by simpa [kTypeChar,
  ← integral_conj, integral_div, mul_div, mul_comm] using (integral_skew_product (fun y ↦
  ((measurePreserving_mul_left _ y⁻¹).mul_right _ y).2) (integrable_of_compactSpace (f :=
  (fun y k ↦ f (y * k * y⁻¹) * conj (weightMinors ν k)).uncurry))).2

