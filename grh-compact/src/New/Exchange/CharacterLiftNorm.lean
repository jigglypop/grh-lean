import Lib.Weil.CompactLift.RallisFormula
import New.Seesaw.GradingsOfY
import New.Selmer.FitTwists

/-! Set-up for this proof: general results applied to the objects of this proof.

How the norm of a theta lift depends on twists. For every tame twist, the theta lift from U(W_j) to
a definite unitary group of much larger rank is injective, and its Gram form is a non-zero
twist-free constant times an explicit count at the level and the twist's conductor times a sum of
Hecke operators, which also enters the chain's norm and so cancels. The Rallis inner product in the
convergent range, with small-support data giving injectivity at a level, is known. Related work:
J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992;
Cossutta–Marshall, Theta lifting and cohomology growth in p-adic towers, arXiv 1106.2765, 2011;
Rallis, Injectivity properties of liftings associated to Weil representations, 1984; Rallis,
L-functions and the oscillator representation, 1987.

Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).

This file: Norm of the adjoint lift from W_j: twist-free constant, explicit count, Hecke sum.
Squared norm of the theta lift from U(1) is a Hecke L-value. -/
seal Finset.univ Finset.sum Finset.prod

open Fin AutChar Finset Fint Fintype Function Matrix AuxPair LevelPlaces Space Sum

seal algFormCoeff

seal petersson

variable {E r n} [Field E] [CMType E] [Fintype n] [Fintype r] [WeilData E] (O : AuxPair E r n) {P}
  (D : Data P) (ϑ : D.TameChar) {s} {j : D.LiftIndex}

/-- Let y be automorphic and rapidly decreasing on U(W), fixed by the principal level at the
places M. Its theta lift by v ⊗ Υ is ∏_{w∈Q} #GL_r(k_w) times its lift by the datum
`modDatum` with real part v and function `AuxPair.levelIndicator`; Υ = `AuxPair.auxDatum`. -/
lemma AuxPair.lift_auxDatum_eq_lift_modDatum v {y} (hy : y ∈ O.W.rapidFunctions) (h : HasLevel y
  (levelOf O.chosenPlace ⊥)) : lift O.pairThetaKernel (integrated _ v O.auxDatum) y = lift
  O.pairThetaKernel (modDatum _ _ _ ((Nat.card (O.TwistGL r) : ℂ) • O.levelIndicator) v) y := by
  have e A f g :=
    (O.pairThetaKernel.lift_equivariant hy.1 (integrated _ v f) (1, (O.twistLift A).1) 1 g).symm
  simp_all [upsilon_eq_sum, ← Prod.mk_one_one, fun A ↦ h _ (mem_levelOf.2 ⟨(O.twistLift A).2, funext
    (congrFun (reduceFamily_liftResidue (w := O.placeAt) _) <| inl ·)⟩),
    (O.pairThetaKernel.exists_clm_lift hy).choose_spec, funext_iff, modDatum, Pi.smul_comp]

omit [WeilData E] in
/-- Let F be γ times `AuxPair.levelIndicator`, γ = ∏_{w∈Q} #GL_r(𝔽_w), on n × r matrices modulo the
product of the places of M and Q. Where F(y) ≠ 0, the rows of y indexed by ι form the identity, and
∑|F(y)|² = γ²(∏_{w∈Q} Nw)^{tr}. -/
lemma AuxPair.levelIndicator_support_and_normSq : let F :=
    (Nat.card (O.TwistGL r) : ℂ) • O.levelIndicator
  (∀ y, F y ≠ 0 → (inclMatrix (O.levelModulus 1).ResRing O.incl)ᵀ * y = 1) ∧ star F ⬝ᵥ F =
    Nat.card (O.TwistGL r) ^ 2 * (∏ i, (O.twistPlace i).q) ^ (O.rankDiff * card r) := by
  let e := Equiv.ofBijective (fun (y : Matrix n r _) i ↦ (y.map (levelResidueAt i) ·))
    (Injective.bijective_of_nat_card_le (fun _ _ ↦
    ((O.levelModulus 1).matrix_ext_modulusResidue O.apart.1).2 ∘ congrFun)
    (by simp [Matrix, ↓Nat.card_pi, O.card_levelModulus_resRing, ↓card_ResField, prod_pow]))
  use ?_, (?_ : O.levelIndicator = (if e · ∈ piFinset fun i ↦ piFinset fun a ↦ ite (i.isRight ∧ a ∈
    (univ.map O.incl)ᶜ) univ {inclMatrix _ O.incl a} then 1 else 0)) ▸ by simp [dotProduct,
    ← e.symm.sum_comp,
    prod_pow, apply_ite, ← card_ResField, card_compl, -mem_compl, -mem_piFinset]; ring!
  repeat simp_all [levelIndicator, (O.levelModulus 1).matrix_ext_modulusResidue O.apart.1, e,
    mem_ite, ← ext_iff, funext_iff, mul_apply, inclMatrix, -elim_inl, -elim_inr]

open ComplexConjugate MeasureTheory Complex MulAction Subgroup

attribute [-simp] Nat.card_eq_fintype_card mem_classAut

variable {E n : _} [Field E] [CMType E] [WeilData E] [Fintype n] (X : LValueData E n)

attribute [local simp] prod_eq_zero_iff card_ResField places_levelModulus classSum apply_eq_evalForm
  AuxPair.rankDiff

/-- For even rank n ≥ 4, ⟨Ξ, Ξ⟩ = C·`hookNumber`·d·L^S(n/2, μ⁻¹)·(∏_{w ∈ Q} Nw)^{n−1}, where d is
the dimension of the weight, S the set of the places of M and Q, and C ≠ 0 depends on X only
through the places of M.

Known result: Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1). -/
lemma LValueData.inner_trivialLift_self_eq_L {k} (hM : 2 * k = card n) (hk : 1 < k) :
    let C := (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ / eulerProd
      (K := E) realZetaCoeff (card n / 2 :); C ≠ 0 ∧ inner ℂ X.trivialLift X.trivialLift =
      C * (∏ i, ((X.chosenPlace i).q - 1) :) * hookNumber X.auxPair.κ (rankAt n) * card (WeylIndex n
      X.auxPair.κ) * X.μ⁻¹.L X.places k * (∏ i, (X.twistPlace i).q :) ^ (card n - 1) := by
  let O := X.auxPair
  have G (w : FinPlace E) := And.intro
    ((index_rangeParabolic (R := ResField w) O.incl).trans (index_stabilizer_line (O.incl ())
    fun _ ↦ forall_congr' (by grind [lt_iff_le_not_ge, le_Prop_eq]))) ((congrArg _ (ext fun _ ↦
    funext_iff.trans Unique.forall_iff : stabilizer (GL n (ResField w)) (inclMatrix (ResField w)
    O.incl).col = _)).trans (index_stabilizer_GL_vector (by simp [inclMatrix, funext_iff])))
  obtain ⟨⟨f, c⟩, ⟨A, B⟩, ⟨⟩⟩ := O.levelIndicator_support_and_normSq, (by simpa [realZetaCoeff,
    apply_ite] : (∀ w : FinPlace E, ‖realZetaCoeff w‖ ≤ 1) ∧ 1 < (k : ℝ)), (by lia : k = card n / 2)
  let S := univ.map ⟨_ ∘ X.placeAt ⊕ᵥ X.placeAt,
    (star_injective.comp X.apart.1).sumElim X.apart.1 X.apart.2⟩
  let D := X.places.conjClosure
  have a w : w ∈ S ↔ w ∈ D := by simp [S, D]; grind [star_star]
  obtain ⟨o, U⟩ := ((stdSpace E Unit).isAutomorphic_const 1).mem_rapidFunctions,
    places_levelModulus (S := X.1) (c := 1) ▸ isSharp_modDatum (stdSpace
    ..) O.b (by simp) _ f (by simp_all [unramified, O]) (by simp [↓c, NeZero.ne])
  have p := by simpa [heckeCoeff, Set.indicator, cpow_neg, ← HeckeChar.atUnif.eq_1] using
    (hasProd_eulerProd (X.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le (S := D)) B).div₀
                 (hasProd_eulerProd A B) (by simp [eulerProd_eq_exp, *])
  obtain ⟨⟨i, P⟩, F⟩ := inner_product_formula (hM ▸ by simpa) O.a O.b (U.clean (O.harmonicPoly
    (highestVector _ O.paramV))) o o, (fockPairing_toPoly_toPoly (conj ∘ highestVector O.κ _)
    _).trans (congrArg _ (gramForm_highestVector_self (O.isHCParam_paramV ·|>.1)))
  let T R := S ∪ R.image star ∪ R
  have Q := tendsto_nhds_unique_of_frequently_eq (.mul p (tendsto_partialIntegral D i))
    tendsto_const_nhds (Filter.frequently_atTop.2 fun R ↦ ⟨T R, le_sup_right, R.induction (by
    simp [-prod_mul_distrib, T, a, partialIntegral, localLevel]; rw [prod_map, prod_sum_type]) fun w
    R _ ↦ .trans ?_⟩)
  by_cases e : w ∈ T R; rw [(?_ : T _ = T R)]; swap
  have ⟨_, t, ht, r⟩ :=
    exists_hasSum_vacuumCoeff_at_place X.hasWeight (X.unramified w ?_) (X.unramified _ ?_) hk
  rw [(?_ : T _ = T R ∪ {w, star w}), prod_union, mul_assoc]
  refine congrArg _ (.trans congr($(Finset.prod_congr rfl ?_) * _) (((hM ▸ r).mul_right _).unique
    (hasSum_partialIntegral_coset _ t (U.vacuum_off _ _ ?_) i (fun _ ↦ ?_) (SetLike.ext ?k) ht :)))
  case' k => simp [localLevel]
  any_goals clear * - e a; grind (gen := 9) [star_star, disjoint_left, mem_localLevel,
    Gf.mem_supportedOn, one_mem]
  erw [(U.partialIntegral_eq _ (y := 1) (by simp) O.detExp 1 1).2] at Q
  have Y := (eq_inv_smul_iff₀ (by simp)).1 ((O.lift_auxDatum_eq_lift_modDatum
    (O.harmonicPoly (highestVector _ O.paramV)) o (by simp)).symm.trans (funext fun _ ↦
    (integral_quotMeasure_eq_classSum (by simpa using! (pairThetaKer ..).theta_rat_mul) (by
    simp_intro _ [X.theta_pairWeil_fockDatum, O]; rfl) _ (X.kernelForm_invariant.2.trans fun _ ↦ by
    simp_intro ..)).trans (congrArg _ ?_) : _ = (_ : ℂ)⁻¹ • ofAlgForm O.paramV 1 X.trivialLift.1))
  erw [← map_toPoly, toPoly_eq_rename_harmonicPoly, MvPolynomial.map_rename, show _ = fockPairing ℂ
    _ _ from (congrArg _ (MvPowerSeries.rename_coe ..).symm).trans (jet_rename ⟨_, ?_⟩ rfl _)] at F
  simp +instances [↓← prod_mul_distrib, ↓X.trivialLift.inner_eq_petersson (stdSpace ..)
    O.isHCParam_paramV, mul_left_comm (conj _), ← Y, O, ↓c, AutChar.L, hM, ← Set.Sum.elim_range,
    realPairWeil_schurCoeffPoly X.isLiftWeight, D, X.card_GL_levelModulus Unit,
    X.card_levelModulus_resRing, Nat.card_pi, X.apart.2, petersson, mul_assoc, ← pow_mul',
    realInner_polyVector, ↓relIndex_levelOf,
    index_pi_univ, auxLevel, HeckeChar.atUnif, mul_pow, realZetaCoeff_factor_mul,
    harmonicPoly_eq_schurCoeffPoly, modDatum, heckeCoeff, G, Nat.card_units,
    Nat.card_congr (Units.mapEquiv (@uniqueRingEquiv Unit (ResField _) ..).toMulEquiv).1] at P Q F ⊢
  simp (disch := simp) only [F, P, ← geom_sum_mul, ← one_div, one_sub_div, prod_mul_distrib,
    eulerProd_eq_exp A B, prod_div_distrib, prod_pow] at Q ⊢
  use by simp [measureReal_univ_ne_zero]
  field_simp (disch := norm_cast; simp [ne_of_gt]) at Q ⊢; rw [Q]
  simp_intro _ [Prod.ext_iff]
  simp [O, algFormCoeff_apply, trivialLift, star_highestVector]
