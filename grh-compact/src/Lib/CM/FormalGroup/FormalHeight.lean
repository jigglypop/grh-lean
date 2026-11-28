import Lib.CM.Genus.QuadraticZeta
import Lib.CM.MainTheorem.ConjugateCurve
import Lib.CM.KroneckerLimit.LogTheta

/-! Known result: Height of the formal group of a CM curve. Only upper bounds are given here, over
the integers of the p-adic complex numbers. An endomorphism of odd degree q has a unit coefficient
in degree at most q, and a vanishing Hasse invariant forces a non-split prime. Source: M. Deuring,
Die Typen der Multiplikatorenringe elliptischer Funktionenkörper (1941); J. Silverman, The
Arithmetic of Elliptic Curves, IV.7; for the Lubin-Tate form, V. Drinfeld, Elliptic modules (1974),
1.7.

Known result: the Chowla-Selberg formula in logarithmic form. It is stated here for prime
discriminant with 2 split, and the area is left in terms of the logarithmic derivative of the
L-function at 1, with no Gamma values. One unit makes the area the same for all conjugate curves.
Source: S. Chowla, A. Selberg, On Epstein's zeta-function, J. reine angew. Math. 227 (1967) 86-110;
B. Gross, On the periods of abelian varieties, arXiv 2005.04194.

Known result: the main theorem of complex multiplication for elliptic curves, in a soft form. The
statement here is only that multipliers with a cluster point in the finite adeles describe the
Galois action on torsion translates of the theta function. The adele is not identified with the
Artin map. Source: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions
(1971), Thm 5.4; J. Milne, Complex Multiplication (2020), 9.17.

This file: Chowla-Selberg area formula for conjugates; soft CM main theorem; sums over ideal
classes. Vanishing Hasse invariant forces a non-split prime and a large coefficient. Endomorphism of
odd degree q has a unit coefficient in degree at most q. -/
seal Finset.univ Finset.sum Finset.prod

open Nat Complex Finset FractionalIdeal IsAlgClosed IsLocalRing QuadField NumberField PowerSeries
  Prod Real

/-- Complex multiplication for theta functions. Let Λ_C = Ω₀𝒪_K and C^σ = `CMLattice.galConjugate`.
There are Ω ≠ 0 with area(C^σ) = |Ω|²√d/2 and a positive integer multiple in Λ_{C^σ}, and a_S ∈ K
for finite S ⊂ K, clustering at a finite adele as S grows, with σ(U_{xΩ₀}θ_C) =
U_{xΩa_S}θ_{C^σ} as Taylor series for x ∈ S.

Known result: Main theorem of complex multiplication for elliptic curves, soft form. -/
lemma CMLattice.complex_multiplication_theta {d} [PrimeSevenModEight d] (C :
  CMLattice d) σ {Ω₀} (h₀ : C.latticeModule = scaledIdeal d (Ω₀, 1)) : let D := C.galConjugate σ
  ∃ Ω : ℂˣ, D.area = ‖Ω.1‖ ^ 2 * √d / 2 ∧ ∃ e : ℕ+, Ω.1 * e ∈ D.latticeModule ∧ ∃ β a,
    MapClusterPt β .atTop (algebraMap (QuadField d) (𝔸f (QuadField d)) ∘ a) ∧ ∀ S :
    Finset (QuadField d), ∀ x ∈ S, taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
    taylorAtZero (D.twistedTranslate 1 (x * Ω * a S) D.θ) := by
  obtain ⟨⟨v, 𝔞⟩, h⟩ := (C.galConjugate σ).exists_latticeModule_eq_scaledIdeal
  cases' classGroup_sq_bijective.2.comp ClassGroup.mk0_surjective (.mk _ 𝔞) with 𝔠
  obtain ⟨p, u, e⟩ := Ideal.absNorm_pos_of_nonZeroDivisors 𝔠, by
    simpa [← h, ↓← map_mul] using @exists_eq_scaledIdeal_mul_of_mk_eq_one d (mk0 _ 𝔠 ^ 2 / 𝔞)
      (by aesop) (scaledIdeal d (v, 𝔞))
  have E := by simpa [↓mem_scaledIdeal, ← coeIdeal_pow] using (congr(· ∈ $e))
  choose a _ H using by simpa [E] using C.exists_taylorVia_twistedTranslate_theta (C.galConjugate σ)
                          σ (by grind [galConjugate]) Ω₀ (by simp [*, mem_scaledIdeal, quadInt])
  refine ⟨u * v * .mk0 𝔠.1.absNorm ?_, ?_, ⟨_, p⟩, (E _).2 ⟨_, Ideal.pow_mem_pow 𝔠.1.absNorm_mem 2,
    ?_⟩, ((isCompact_Ô.smul (𝔠.1.absNorm⁻¹ : QuadField d)).exists_mapClusterPt_of_frequently
    (.of_forall (⟨_, coe_mem_Ô <| a ·, (map_mul ..).symm⟩))).imp fun β b ↦ ⟨_, b.2, ?_⟩⟩ <;>
    simp [area_eq_of_eq_scaledIdeal e, field, coeIdeal_absNorm, mul_assoc, p.ne'] at H ⊢; exact H

/-- Splitting a sum over ideals by classes: let fractional ideals 𝔟_c represent each class once,
f(0) = 0, and ∑_{y ∈ 𝔟_c} f(|Ny|/N𝔟_c) = S_c. Then ∑ w·f(NI) over integral ideals I equals ∑
S_c, w the number of units (0 if infinite). -/
lemma hasSum_ideal_classes {K ι} [Field K] [NumberField K] [Fintype ι] {𝔟 : ι → _} (f : ℚ → ℝ)
    (h : ∀ C, ∃! c, ClassGroup.mk K (R := 𝓞 K) (𝔟 c) = C) (f0 : f 0 = 0) {S : ι → ℝ}
    (hS : ∀ c, HasSum (fun y : (𝔟 c).1.1 ↦ f (|Algebra.norm ℚ y.1| / absNorm (𝔟 c).1)) (S c)) :
    HasSum (Nat.card (𝓞 K)ˣ * f ·.absNorm : Ideal (𝓞 K) → ℝ) (∑ c, S c) := by
  choose Φ m using fun {c} {y : (𝔟 c).1} ↦ (le_one_iff_exists_coeIdeal.1
    (div_le_one_of_le₀ (spanSingleton_le_iff_mem.2 y.2) bot_le)).imp fun J e {I} ↦
    coeIdeal_inj (J := I).symm.trans (e ▸ div_eq_iff_mul_eq (by simp))
  convert! hasSum_sum fun c _ ↦ (hS c).tsum_fiberwise (@Φ c) with I
  simp [← absNorm_span_singleton (𝓞 K), ← m.1 (_ : _ ⁻¹' {I}).2, coeIdeal_absNorm, ← sum_mul,
    ← cast_sum, or_iff_not_imp_right]; intro
  obtain ⟨c, ⟨⟨z, g⟩⟩⟩ := by simpa [← mul_eq_one_iff_eq_inv', ← map_mul,
    ClassGroup.mk_eq_one_iff, ↓isPrincipal_iff] using h (.mk K (.mk0 I (by aesop)))⁻¹
  erw [Fintype.sum_eq_single _ fun c e ↦ @card_of_isEmpty _ ⟨by simp [*]; tauto⟩,
    @Set.ext _ (_ ⁻¹' {I}) (.range (· • ⟨z, spanSingleton_le_iff_mem.1 (g ▸ mul_le_of_le_one_left'
    coeIdeal_le_one)⟩)) fun y ↦ m.trans (g.congr_left.trans (spanSingleton_eq_spanSingleton.trans
    (exists_congr (by simp [Subtype.ext_iff])))), card_range_of_injective
    ((smul_left_injective _ (by aesop)).comp (@Units.ext _ _))]

/-- Chowla–Selberg, mean area: some complex u, a unit for all p and ι, satisfies area(Λ^σ)·|σu|²
= π·exp(γ − Re L′/L(1, χ_K))·2π/√d for every σ ∈ Aut(ℂ/K), γ Euler's constant.

Known result: Chowla-Selberg formula in logarithmic form. -/
lemma CMLattice.chowla_selberg {d} [PrimeSevenModEight d] (C : CMLattice d) : ∃ u,
  (∀ p [Fact p.Prime] [PadicPlace p], ‖ιₚ u‖ = 1) ∧
  ∀ σ, (C.galConjugate σ).area * ‖σ u‖ ^ 2 = π * rexp (chowlaSelbergConst d) * (2 * π / √d) := by
  choose 𝔞 _ using
    ClassGroup.induction (R := 𝓞 (QuadField d)) (QuadField d) (P := (∃ a, .mk _ a = ·)) (⟨·, rfl⟩)
  choose D u q using fun c ↦ C.exists_latticeModule_eq_scaledIdeal_mul (𝔞 (c ^ 2) / 𝔞 c)
  obtain ⟨i, k⟩ := (@Units.inv_mul_le_iff _ _ _ _ <| (scaledIdeal d).toHomUnits ·),
    classNumber_pos (QuadField d)
  obtain ⟨r, h⟩ := fun {c} ↦ (i _).2 (q c).le, succ_mul_pos 11 k, NeZero.pos d
  refine (exists_pow_nat_eq (∏ c, u c ^ 12 * ((D c).a₁ ^ 4 - 64)) h).imp fun w _ ↦ ⟨fun p _ _ ↦
    ?_, fun σ ↦ (C.galConjugate σ).exists_latticeModule_eq_scaledIdeal.elim fun x
    e ↦ ?_⟩ <;> rw [← pow_left_inj₀ (by simp)
    (by bound) h.ne'] <;> simp [sq, mul_pow, ← norm_pow, ← map_pow, map_ofNat, *]
  have n {f} i (e := by simp [snd_prod, classGroup_sq_bijective.prod_comp]) : ‖ιₚ _‖ ≤ 1 :=
    prod_induction_nonempty f (∀ z ∈ scaledIdeal d ·,
    ιₚ z ∈ valRingCp p) (by simp_intro ..; induction ‹_› using
    Submodule.mul_induction_on' <;> aesop) (card_pos.1 k) i _ (mem_scaledIdeal.2 ⟨1, e, rfl⟩)
  simp [prod_pow, norm_disc_eq_one, by simpa [fst_prod] using (n fun c _ _ ↦ norm_le_one_of_isogeny
    _ ∘ Submodule.mul_le.1 (q c).ge _).antisymm (by simpa [-inv_mk, field] using (n fun c _ _ ↦
    norm_le_one_of_isogeny _ ∘ Submodule.mul_le.1 r _))]
  have G {C} : (galConjugate C σ).a₁ = σ C.a₁ := by grind [galConjugate]
  have A {C D x} : scaledIdeal d x * latticeModule C ≤ latticeModule D → scaledIdeal d (x.1.map σ,
    x.2) * (C.galConjugate σ).latticeModule ≤ (D.galConjugate σ).latticeModule := by
    simp [Submodule.mul_le, mem_scaledIdeal]
    use fun h _ y m b e ↦ by simpa [*, by simpa using σ.commutes] using! (conj_isogeny_mem_lattice σ
      G G (exists_isIsogeny_of_mul_mem_lattice (h _ y m b rfl)).choose_spec).1
  have R {c} := by simpa [e, ← map_mul] using (A (q c).ge).antisymm' ((i _).1 (A r :))
  choose F _ hF S using fun c ↦ kronecker_limit ((D c).galConjugate σ).1 (2 / √d) (by simpa)
  obtain ⟨b, a⟩ := (HasDerivWithinAt.fun_sum (u := univ) fun c _ ↦ hF c).ofReal_comp,
    ((differentiable_riemannZeta₁ _).hasDerivAt.mul ((analyticAt_entireL (@quadTwist 1 1 d _)
    1).differentiableAt.hasDerivAt.const_mul _)).comp_ofReal.hasDerivWithinAt
  have := tendsto_nhds_unique (a.continuousWithinAt.congr' ?e) b.continuousWithinAt
  have e2 := (uniqueDiffWithinAt_Ioi 1).eq a (b.congr_of_eventuallyEq ?e this)
  simp [-ofReal_sum, ← G, ← disc_eq, chowlaSelbergConst, logDeriv] at this e2 ⊢
  rw [← mul_div_mul_left, eq_sub_of_add_eq' e2]
  apply log_injOn_pos <;> simp [-ofReal_mul, classGroup_sq_bijective.sum_comp (Real.log <|
    𝔞 · |>.1.absNorm), ← mul_sum, ← sum_div, area_eq_of_eq_scaledIdeal e, ↓weierstrass_disc_ne_zero,
    classNumber, log_div, area_eq_of_eq_scaledIdeal R, log_prod,
    ne_of_gt, Real.log_mul, *, (absNorm_nonneg _).lt_iff_ne', prod_eq_zero_iff]
  positivity; field; swap; filter_upwards [Ioo_mem_nhdsGT one_lt_two] with s ⟨h, k⟩
  rw [← (hasSum_ideal_classes (_ * · ^ _) _ _ fun c ↦
    ((latticeEquiv R).hasSum_iff.2 (S c ..)).congr_fun
    fun y ↦ congr(_ * $_ ^ _)).tsum_eq, ofReal_tsum] <;> simp [*, tsum_mul_left, ofReal_cpow, field,
    by simpa using (hasSum_eulerProd 1 (by simp) h).tsum_eq.trans (@eulerProd_one_eq_zeta_mul d _ _
    h), abs_norm_eq_norm_sq, area_eq_of_eq_scaledIdeal R,
    latticeEquiv, sq, ← eq_div_iff_mul_eq', riemannZeta_eq_inv_sub_mul, ne_of_gt, one_pos.trans h]
  aesop

attribute [local simp ↓] CMLattice.two_t_mem CMLattice.translatedWp Finset.Nat.antidiagonal_succ
  HasSubst.of_constantCoeff_zero' coeff_X_pow_mul' isUnit_iff_constantCoeff subst_add
  subst_comp_subst_apply subst_mul subst_pow _root_.pow_dvd_pow_iff pow_mul' taylorAtZero_mul
