import Lib.Weil.DualPair.ThetaIntegralLaws

/-! Part of: Siegel–Weil formula in the convergent range (known result; see
Lib.SiegelWeil.Formula.SiegelWeilFormula).

This file: Lagrangians, their zero terms, torus action and integrable bound for the theta integral.
Height bounds for zero terms under the parabolic and along the torus. -/

open ContinuousLinearMap ENNReal Filling Fintype Matrix Real Space Subsingleton Splitting

attribute [-simp] map_zero

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] [Fintype n₁]
  [Fintype r] {s t s₁} {S : Space E n s} {S₁ : Space E n₁ s₁} (T : Space E m t) {p : Type}
  [Fintype p] (D₁ : S.Splitting S₁ r) {A : Matrix n r E} (S' : Space E n s) (T' : Space E m t)

/-- The type of splittings of the space T (its explicit argument) into p hyperbolic planes with
zero-dimensional complement, i.e. decompositions T = lE^p ⊕ kE^p. -/
abbrev CompleteSplitting (p : Type) [Fintype p] := T.Splitting (stdSpace E Empty) p

/-- The Weil representation of the pair (S,T) on Hom(S,T) with characters υ^{⌊n/2⌋} and 1, where
n is the rank of S. -/
noncomputable abbrev splitWeil := pairWeil S' T' (1 * WeilData.upsilonU1 ^ (card n / 2)) 1

/-- The type of E-subspaces L of E^n equal to their own orthogonal complement for the form x*Jy
of S. -/
abbrev Lagrangian := {L : Submodule E _ // ∀ y, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ S'.J *ᵥ y = 0}

lemma sourceTerm_zero : D₁.sourceTerm T 0 = (D₁.homSource T).zeroTerm := by ext; simp [sourceTerm]

variable (P : CompleteSplitting S p) (L : Lagrangian S) (γ : U S.J)

section

attribute [local simp] Splitting.comp splitWeil star_mulVec_dotProduct

attribute [simp] sourceTerm_zero ideleAbs_det_dyadicDiag_natCast sqrt_sq_eq_abs abs_of_nonneg

attribute [local simp ←] ext_iff Matrix.mul_assoc

omit [WeilData E] in
@[local simp↓] lemma forall_colSpan_dot_eq_zero_iff {y} : (∀ x ∈ colSpan A, star x ⬝ᵥ y = 0) ↔
  Aᴴ *ᵥ y = 0 := ⟨fun h ↦ funext (h _ ⟨_, A.mulVec_single_one ·⟩), by aesop⟩

lemma exists_decomp_of_orth : ∀ y, D₁.kᴴ *ᵥ S.J *ᵥ y = 0 → ∃ a w, D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
  simp_all [(mulVec_surjective_iff_exists_right_inverse.2 ⟨_, (mul_eq_one_comm_of_card_eq _ _ _ (by
                      simp +arith [D₁.card_eq])).1
    (HasLeftInv.of_isUnit_gram (D₁.gram_eq_hypSum ▸ isUnit_J _)).choose_spec⟩).forall]

/-- For a complete splitting P of S and an adelic matrix x, the continuous functional φ ↦ φ[x], the
value at x in the Schrödinger model attached to P. -/
noncomputable def mixedValue x := θ _ ∘L P.sourceTerm T x

/-- For a complete splitting P of S, the Lagrangian kE^p spanned by the columns of its matrix k. -/
def CompleteSplitting.lagrangian : Lagrangian S :=
  ⟨colSpan P.k, by simpa [iff_def, forall_and, eq_zero P.i] using exists_decomp_of_orth P⟩

omit [WeilData E] in
lemma Lagrangian.eq_of_le {L L' : Lagrangian S} : L.1 ≤ L' → L =
  L' := by grind +extAll [IsConcreteLE.le_iff]

/-- For a Lagrangian L of S, a chosen rank r and splitting S = lE^r ⊕ kE^r into dual isotropic
frames l, k such that kE^r = L. -/
noncomputable def Lagrangian.completeSplitting :
  {P : Σ r, CompleteSplitting S (Fin r) // P.2.lagrangian = L} := Nonempty.some (by
  have ⟨k, i, h⟩ := exists_basis_matrix L.1
  have o {y} := h ▸ L.2 y; simp at o
  obtain ⟨_ | _, _, V, P, rfl⟩ := S.exists_splitting i (ext_col (o.1 ⟨_, k.mulVec_single_one ·⟩))
  use ⟨_, by use P.k, P.l, 0 <;> simp [P.card_eq]⟩, eq_of_le h.le
  simpa [IsUnit.ne_zero] using congr(P.iᴴ *
    S.J * $((exists_mul_eq_of_col_mem_range (o.2 congr(col $P.gram_ki ·))).choose_spec.symm)))

/-- The zero term ev_L along a Lagrangian L: the value at 0 in the Schrödinger model of a chosen
complete splitting with kE^r = L. -/
noncomputable def Lagrangian.zeroTerm := mixedValue T L.completeSplitting.1.2 0

/-- For every complete splitting S = lE^p ⊕ kE^p and datum f on Hom(S,T), the zero term of f
along the Lagrangian kE^p is f[0] in the Schrödinger model of this splitting: the zero term
does not depend on the chosen splitting. -/
lemma zeroTerm_lagrangian_eq_theta f : P.lagrangian.zeroTerm T f = θ _ ((P.homSource T).zeroTerm
  f) := (exists_mul_eq_of_col_mem_range (P.lagrangian.completeSplitting.2.ge ⟨_, mulVec_single_one
  _ ·⟩)).elim fun _ h ↦ by simp [Lagrangian.zeroTerm, mixedValue, P.zeroTerm_homSource_congr, ← h]

lemma mixedValue_splitWeil h x f : mixedValue T P x (splitWeil S T (1, h) f) =
  mixedValue T P (h⁻¹.mat * x) f := by
  simpa [P.card_eq, pairWeil, eq_one (G.onHom _)] using! congr($(P.sourceTerm_levi T 1 1 1 1 ..) 0)

/-- For x ∈ ℕ^p, the operator 2^{−f·rk T·∑x_i} ω(levi(diag 2^{x_i})), with 2 the archimedean
idele and f the number of infinite places. -/
noncomputable def normalisedTorus (x : p → ℕ) := (((2 ^ numInfPlaces E) ^ ∑ i,
  x i) ^ card m : ℂ)⁻¹ • splitWeil S T (P.levi (dyadicDiag (x ·), 1), 1)

@[simp] lemma normalisedTorus_zero : normalisedTorus T P 0 = 1 := by simp [normalisedTorus,
  dyadicDiag, ← Pi.one_def]

/-- If rk T > 2p, there is a measurable N ≥ 0 with finite integral over [U(T)] such that |θ(ω(1,h)
A_x f)| ≤ N(h)‖f‖ for all h, f and x ∈ ℕ^p, where A_x = `normalisedTorus` T P x. -/
lemma theta_normalisedTorus_le (hm : 2 * card p < card m) : ∃ N, Measurable N ∧ ∫⁻ h,
  N h ∂T.quotMeasure ≠ ⊤ ∧ ∀ h x f, ‖θ _
  (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ N h * ‖f‖ₑ := by
  choose B k M hM using (P.homSource T).exists_tsum_mixedTerm_le
  have hB := (k.prod (isCompact_closedBall_prod_integral (E := E)).matrix).image_auto (fun (a,
    (c : Matrix p p (𝔸 E))) ↦ vecToMat a * c) (by fun_prop [vecToMat])
  refine ⟨_, .mul_const ?N (‖θ ((stdSpace E Empty).hom T)‖ₑ * M), MeasureTheory.lintegral_mul_const
    _ ?N ▸ mul_ne_top (T.lintegral_encard_ne_top hB (by lia)) coe_ne_top, fun h x f ↦ ?_⟩
  use .comp .of_discrete (measurable_encard.comp (measurable_pi_iff.2 fun _ ↦
    hB.isClosed.preimage_of_continuous (f := fun x ↦ _ * (G.mat x⁻¹ * _) * _).measurableSet.mem))
  grw [← (P.hasSum_theta_sourceTerm ..).tsum_eq, enorm_tsum_le_tsum_enorm, mul_left_comm, mul_assoc,
    ← Set.encard_mono ?_, ← hM (.mk' (fun ξ ↦ matToVec ((T.toRatCoords h).1⁻¹.1 * ξ.map toAdele *
    (dyadicDiag (E := E) (x ·)).1)) (by open MatMul in simp [Matrix.map_add])),
    ← ENNReal.tsum_mul_left, ← (θ _).le_opENorm]; gcongr; erw [mixedValue_splitWeil]
  simpa [← sourceTerm_eq_mixedTerm, normalisedTorus, P.card_eq, ← ofReal_norm, field, toRatCoords,
    G.mat] using! congr(‖$(P.sourceTerm_levi T 1 1 (dyadicDiag (x ·)) 1 1 ..) 0‖).le
  use fun ξ k ↦ ⟨(_, _), ⟨k, dyadicDiag_inv_mem x⟩, by simp⟩

end

seal CStarMatrix

attribute [local simp ←] ext_iff Matrix.mul_assoc map_mul

