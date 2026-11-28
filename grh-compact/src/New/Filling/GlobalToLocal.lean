import New.Filling.GlobalSieve
import New.Filling.TopFloor
import New.Filling.AmplitudeSums

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Set-up for this proof: general results applied to the objects of this proof.

Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Dictionary between global data and the places in T; phase sums as local integrals. -/

open Complex Subgroup Classical ComplexOrder ENNReal Function Matrix MeasureTheory SemilocalField
  Set Valued

namespace Filling

attribute [-instance] NumberField.IsCMField.of_isAbelianGalois

attribute [-simp] Filter.eventually_atTop splitGram_eq_ite_oppositeIndex coe_units_inv
  Nat.card_eq_fintype_card Nat.cast_mul
  Sum.forall Unitary.mul_star_self_of_mem inv_mul_cancel₀ star_ofNat

variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))

/-- The element x of the finite adelic unitary group and its inverse have entries integral at
every place outside T. -/
abbrev IsIntegralOff (x : S.GFin) := x.1 ∈ intGL _ (integralOff T)

variable {𝔰 : Shape} (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] (x :
  S.GFin)

/-- The homomorphism from the finite adelic unitary group (lattice basis) to the unitary group
over the product of the completions at T, taking components at T. -/
noncomputable def toPlaces :=
  U.map (evalPlaces T) (star_evalPlaces T · |>.symm) (S.map_splitGram_latMiddle _)

/-- F is a standard level on ∏_{w∈T} E_w (3ϱ+6 further hyperbolic pairs, orthonormal part of
size |κ| − 6ϱ − 13) with modulus g, and P has the character `Filling.charOnPlaces`. -/
class IsFillingLevel [P : IntegralPlace (LocProd T)] (F : Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
  (S.latMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)) : Prop extends P.IsStdLevel F where
  psi_eq : P.ψ = S.charOnPlaces T
  g_eq : F.g = S.gIdele.map (evalPlaces T)

/-- A finite adele is integral off T for all sufficiently large finite sets T of finite places. -/
lemma eventually_mem_integralOff (a : 𝔸f E) : ∀ᶠ T in .atTop, a ∈ integralOff T :=
  Filter.eventually_atTop.2 ⟨a.2.toFinset, by simp [integralOff, compl_subset_comm]; tauto⟩

/-- For finite T₀ ⊂ E^×, there are arbitrarily large finite conjugation-stable sets T of finite
places off which all t^{±1} (t ∈ T₀), 1/g, 1/N, and the lattice basis matrix `Filling.latBasis`
and its inverse are integral. -/
lemma exists_places_integralOff (T₀ : Finset Eˣ) : ∃ᶠ T in .atTop, T.StarStable ∧
  (∀ t ∈ T₀, ↑t ∈ ratIntegralOff T ∧ ↑t⁻¹ ∈ ratIntegralOff T) ∧ Fact (↑S.gIdele⁻¹ ∈ integralOff T) ∧
  S.latBasis ∈ intGL _ (integralOff T) ∧ (S.N : E)⁻¹ ∈ ratIntegralOff T :=
  (Filter.frequently_atTop.2 fun T ↦ ⟨T ∪ T.image star, by simp, ⟨by aesop⟩⟩).and_eventually
  (by simp [mem_intGL, eventually_mem_integralOff, fact_iff])

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

/-- Every element y of the unitary group over the completions at T is the projection of a finite
adelic element x integral off T, with x in 𝖴 if y is, and in 𝖧 if y is. -/
lemma exists_toPlaces_eq y : ∃ x, S.toPlaces T x = y ∧ S.IsIntegralOff T x ∧
  (y ∈ besselU → x ∈ besselU) ∧ (y ∈ besselH →
  x ∈ besselH) := let f : GL 𝔰.BesselIndex _ →* _ :=
    unitsMapNonUnital ⟨⟨(Matrix.map · (adeleOfLocal T)), by simp⟩, by simp, by aesop⟩
  ⟨⟨f y, have ⟨z, k⟩ := add_left_surjective 1 y.1.1
    by simpa [mem_U, ← k, ← S.map_splitGram_latMiddle (evalPlaces T), mul_add, add_mul, add_assoc,
      f, ← ext_iff, mul_apply, adeleOfLocal_evalPlaces_mul, adeleOfLocal_star,
      mul_comm (star _), -Fintype.sum_sum_type] using! congr(Matrix.map $(mem_U.1 y.2) (adeleOfLocal
      T))⟩, by ext : 3; show evalPlaces T (_ + adeleOfLocal T _) = _; simp, mem_intGL.2
    (by constructor <;> exact IsIntMatrix.one.add fun _ _ ↦ adeleOfLocal_mem_integralOff T _), by
       constructor <;> simpa [mem_besselU, mem_floorGroup, f] using!
         (congrArg (adeleOfLocal T) <| · · · ·)⟩

lemma mem_unitaryLevel_iff {u} (h : ↑u⁻¹ ∈ integralOff T) : x ∈ unitaryLevel (Ô E) u _ ↔
  S.IsIntegralOff T x ∧ S.toPlaces T x ∈ unitaryLevel O (u.map (evalPlaces T)) _ := by
  have i (k : x.1 ∈ _) := (k.isIntMatrix.sub .one).smul h
  simp [unitaryLevel, mem_intGL, IsIntMatrix, mem_Ô_iff T, Units.smul_def, forall_and] at i ⊢; tauto

lemma mem_latStabilizer_iff : x ∈ S.latStabilizer ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈
  unitaryLevel O 1 _ := by simp [latStabilizer, ← unitaryLevel_one, mem_unitaryLevel_iff (T := T)]

/-- For every conjugation-stable finite set T of finite places of E, the product ∏_{w∈T} E_w
carries the structure of a finite place with character `Filling.charOnPlaces` and a standard level
of modulus g, as in `Filling.IsFillingLevel`. -/
lemma exists_isFillingLevel [WeilData E]
    (T : Finset _) [T.StarStable] : ∃ _ : IntegralPlace (LocProd T), ∃ F,
  S.IsFillingLevel T F := by
  obtain ⟨y, a, τ, b, e, s, t⟩ := IsAdelic.exists_skew_unit (A := LocProd T)
  let B := {b : skewAdjoint (LocProd T) | b.1 ∈ O}
  let ν := Measure.addHaarMeasure ⟨⟨B, isCompact_O.preimage_val isClosed_skewAdjoint⟩, 0,
    isOpen_O.preimage_val.interior_eq.ge O.zero_mem⟩
  let := TraceOne.mk τ t
  have sp := (map_restrict_addHaar_eq (ν.prod ν) volume (.mk' (fun p ↦ τ * y * p.1.1 + p.2.1) (by
    simp; grind)) (by measurability) .univ (fun x ↦ ⟨(skewPart (-y * x), skewPart (star τ * x)), by
    simp; grind⟩) isCompact_O.measurableSet (C :=
    B ×ˢ B) (Set.ext fun ⟨a, b⟩ ↦ let x := τ * y * a + b
    by simp; grind [(by simp [x]; grind : -y * (x + star x) = a), mul_mem, IsStarStable.star_mem,
          add_mem_cancel_left])).1
  obtain ⟨n : ν B = 1, _⟩ := Measure.addHaarMeasure_self, S.ϱ_le_k; simp [volume_O, n] at sp
  have d a : (∀ r ∈ O, S.charOnPlaces T (r * a) = 1) ↔ a ∈ O := .trans
    (by simp [locProd_O_eq_map_evalPlaces, charOnPlaces, adeleOfLocal_evalPlaces_mul, -map_mul])
    ((S.forall_selfDualChar_mul_eq_one_iff (adeleOfLocal T a)).trans (by simp [mem_Ô_iff T]))
  choose _ m i using fun x : LocProd T ↦ (locallyIntegrable_sqrt_inv_norm _ <| x ·)
  let P := IntegralPlace.mk (toPlace :=
    ⟨.mkOfMulEqOne _ _ e, ν, ⟨⟨fun x ↦ (.ofReal (genIndex x))⁻¹, by simp⟩,
    by simp [↓map_mul, ENNReal.mul_inv, genIndex_eq_inv_prod_norm, Finset.prod_nonneg]⟩,
    S.charOnPlaces T, 1, continuous_ψf.subtype_val.comp ((continuous_adeleOfLocal T).const_mul
    _), by simp [genIndex_eq_inv_prod_norm]; fun_prop, by simp [s], ⟨by fun_prop, sp⟩, by
    simp; simp [genIndex_eq_inv_prod_norm], fun _ _ g u ↦ (map_smul_eq_inv_distribHaarChar_smul
    (GeneralLinearGroup.mk'' g u)).trans (by simp [distribHaarChar_GL_eq_det isOpen_O isCompact_O
    valPair]), by simpa [Pi.isUnit_iff, -Subtype.forall] using! (Measure.ae_eval_ne _ · _), ⟨_, fun
    x ↦ ⟨_, by simp [set_pi_mem_nhds, m], (Integrable.fintype_prod_dep (i x)).mono_measure
    (Measure.restrict_pi_pi ..).le⟩, fun _ ↦ by
    erw [inv_inv, genIndex_eq_inv_prod_norm, ← enorm_pow, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib]; clear * -
    grw [← Real.ofReal_le_enorm]; gcongr; grind [Real.sqrt_nonneg]⟩, by simp [charOnPlaces],
    -- the kernel of Plancherel's inequality is the indicator of the integers
    by
    have q z := setIntegral_char (ν := volume) (M := O.toAddSubgroup) isOpen_O (χ :=
      S.charOnPlaces T ∘ (star · * z))
    clear * - d q; refine ⟨_, IsClopen.continuous_indicator ⟨isCompact_O.isClosed, isOpen_O⟩
      continuous_one, ?_, ?_, ?_, (lintegral_mono ?_).trans ((lintegral_indicator_one_le _).trans_eq
      volume_O)⟩ <;> simp_all [integrable_indicator_iff, isCompact_O.measurableSet, Pi.one_def,
      Pi.le_def, Measure.real_def, volume_O, ← integral_indicator, indicator_apply,
      AddChar.map_add_eq_mul, add_mul, apply_ite ofReal, apply_ite enorm] <;> grind
      [IsStarStable.star_mem, star_star]⟩) ⟨b, neg_mem a, a, rfl, n⟩ d (congrFun rfl)
  have ⟨k, l, h⟩ := exists_orthonormal_Ô (E := E) S.isUnimodular_latMiddle.splitGram
  let c := U.conj k h; have t : Continuous c := .subtype_mk (by fun_prop) _
  refine ⟨P, .imp (fun F h ↦ .mk (toIsStdLevel :=
    ⟨h.1, ⟨by grw [idealZeta_locProd_le, idealZeta_intAdeles_pow_le _ S.degree_le], by simp; lia⟩,
    Measure.haar.inv, { toIsMulLeftInvariant := ?_ }, inferInstance⟩) rfl h.2)
    (P.exists_isLatticeLevel (by simp) (by simp [gIdele_val]) (by simp; omega))⟩
  simpa using (map_restrict_haar_eq (Z := Gf ..) volume _ ((S.toPlaces T).comp c.toMonoidHom)
    ((U.continuous_map : Continuous (S.toPlaces T)).comp t).measurable
    ((isOpen_intGL (isOpen_integralOff T)).preimage_val.preimage t ).measurableSet
    (exists_toPlaces_eq · |>.elim fun g h ↦ ⟨c.symm g, by simp [mul_mem_cancel_left,
    mul_mem_cancel_right, h]⟩) P.measurableSet_unitaryLevel (C := Kf E 𝔰.BesselIndex)
    (Set.ext fun g ↦ (and_comm.trans mem_latStabilizer_iff.symm).trans (le_normalizer l _).symm)).2

variable [P : IntegralPlace (LocProd T)] {F} [hF : S.IsFillingLevel T F] [hT :
  Fact (↑S.gIdele⁻¹ ∈ integralOff T)] (k l : S.latStabilizer)

lemma _root_.IntegralPlace.md_evalPlaces_rpow_half {x : Eˣ} (h : ↑x ∈ ratIntegralOff T ∧
  ↑x⁻¹ ∈ ratIntegralOff T) : P.md (evalPlaces T x) ^ (2⁻¹ : ℝ) = (∏ v, ‖Φ v x.1‖ₑ)⁻¹ := by
  let u := x.map (ratToPlaces T).1
  erw [inv_eq_iff_eq_inv.1 (P.inv_md_eq_sqrt_genIndex_sq u),
    (sqrt_genIndex_le_prod_norm T ⟨x.ne_zero, h.1⟩).antisymm (by
    simpa [u, genIndex_eq_inv_prod_norm] using
      inv_anti₀ (Real.sqrt_pos.2 (genIndex_pos u⁻¹)) (sqrt_genIndex_le_prod_norm T ⟨by simp, h.2⟩))]
  simp [inv_rpow, ← rpow_natCast_mul, ofReal_prod_of_nonneg]

lemma IsFillingLevel.mem_principalLevel_iff : x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧
  S.toPlaces T x ∈ F.congGroup := by rw [principalLevel_eq_unitaryLevel, mem_unitaryLevel_iff hT.1,
  ← hF.g_eq]

lemma IsFillingLevel.reduction_eq_iff : S.reduction k = S.reduction l ↔
  (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congGroup := by
  obtain ⟨l, rfl⟩ := mul_left_surjective k l
  simpa [principalLevel, mem_latStabilizer_iff.1 l.2] using hF.mem_principalLevel_iff (x := l)

lemma IsFillingLevel.md_g : P.md F.g = (S.g ^ numInfPlaces E : ℝ≥0∞)⁻¹ ^ 2 := by
  simpa [hF.g_eq, gIdele_val, ↓rpow_inv_rpow, ← ofReal_norm] using congr($(P.md_evalPlaces_rpow_half
    ⟨((mem_Ô_iff T).1 S.gIdele_mem).2, hT.1⟩) ^ (2 : ℝ))

lemma IsFillingLevel.g_pow_mul_unipotentMass : S.unipOrder * F.unipotentMass = 1 := by
  simp [-Finset.sum_add_distrib, Level.unipotentMass, Level.floorModulus, hF.md_g,
    ← rpow_natCast_mul, ← pow_mul _ 2, ← pow_succ, Finset.prod_pow_eq_pow_sum]
  rw [pow_mul, (?_ : Finset.sum .. = _), ← mul_pow]; simp [ENNReal.mul_inv_cancel]
  exact 𝔰.ϱ.rec (by simp) (by grind [Finset.sum_range_succ'])

/-- Let 1/g be integral off T, and let μ be s-finite, right invariant under the T-components of
a subgroup B, and carried by T-components of elements of B integral off T. Then |image of B
∩ K in Gq|·μ(K(g)) = μ(K), both groups read at T. -/
lemma IsFillingLevel.card_reducedImage_mul {B μ} [SFinite μ] (a : ∀ᵐ z ∂μ, ∃ x ∈ B, S.toPlaces T x =
  z ∧ S.IsIntegralOff T x) (r : ∀ x ∈ B, μ ∗ₘ .dirac (S.toPlaces T x) = μ) : Nat.card
  (S.reducedImage B) * μ F.congGroup = μ (unitaryLevel P.R 1 (S.latMiddle _).splitGram) := by
  choose k c b using fun s : S.reducedImage B ↦ s.2
  refine .trans ?_ ((measure_iUnion (fun s t n ↦ disjoint_left.2 fun z u v ↦ n (by
    ext1; simpa [← b, hF.reduction_eq_iff] using mul_mem (inv_mem u.out) v)) fun s ↦
    measurable_mul_const (S.toPlaces T (k s)) (P.measurableSet_unitaryLevel (g := F.g))).symm.trans
    (measure_congr (a.mono fun | _, ⟨x, a, rfl, o⟩ => propext (mem_iUnion.trans ⟨fun ⟨s, n⟩ ↦
    (mul_mem_cancel_right (mem_latStabilizer_iff.1 (k s).2).2).1 (P.unitaryLevel_le_unitaryLevel_one
    n), fun n ↦ ⟨_, by simpa using (hF.reduction_eq_iff ..).1 (b ⟨_,
    ⟨x, mem_latStabilizer_iff.2 ⟨o, n⟩⟩⁻¹, inv_mem a, rfl⟩).symm⟩⟩))))
  simp_all [← (measurableEmbedding_mulRight _).map_apply, ← μ.mconv_dirac, Nat.card_eq_fintype_card]

variable [WeilData E]

/-- The image of the Bessel subgroup in the finite level group has order |image of
H|·`unipOrder`. -/
lemma card_reducedImage_besselS : .card (S.reducedImage besselS) =
  .card (S.reducedImage besselH) * S.unipOrder := by
  obtain ⟨T, _, -, _, -⟩ := (S.exists_places_integralOff ∅).exists; obtain ⟨P, F, hF⟩ :=
    S.exists_isFillingLevel T
  have := hF.card_reducedImage_mul (B := besselU ..) (ae_ascConv_mem_unipotentBelow.mono fun z h ↦
    (exists_toPlaces_eq z).imp (by
    simp_all [unipotentBelow_eq_besselU])) fun _ h ↦ (ascConv_heisenbergMeasure_invariant
    ((unipotentBelow_eq_besselU le_rfl).ge (h.map_mem_unitriangularOn _))).1
  simp [-Finset.prod_mul_distrib, hF.ascConv_unitaryLevel, hF.integral_data,
    Level.floorModulus] at this
  erw [← Nat.card_eq_of_bijective _ ⟨(mul_injective_of_disjoint (disjoint_def.2 ?_)).codRestrict fun
    ⟨p, q⟩ ↦ mul_mem (map_mono (comap_mono fun _ ↦ mem_unitriGroup_of_mem_besselU) p.2)
    (map_mono (comap_mono fun _ ↦
    mem_unitriGroup_of_mem_floorGroup) q.2), ?_⟩, Nat.card_prod, mul_comm]; congr
  exact_mod_cast (F.unipotentMass_ne_zero_and_ne_top.elim ENNReal.mul_left_inj).1
    (this.trans hF.g_pow_mul_unipotentMass.symm)
  rintro _ ⟨u, a, _⟩ ⟨k, b, rfl⟩
  simpa [← principalLevel_eq_unitaryLevel, principalLevel] using mem_unitaryLevel_of_besselU_mul
    (inv_mem a) b (S.principalLevel_eq_unitaryLevel.le ⟨u⁻¹ * k, by simp_all⟩)
  rintro ⟨_, ⟨_, m⟩, j, rfl⟩; obtain ⟨u, a, h, b, rfl⟩ := mem_besselS.1 j
  lift h to S.latStabilizer using (mem_unitaryLevel_of_besselU_mul a b (unitaryLevel_one.ge m)).1
  use ⟨⟨_, ⟨_, m⟩ / h, by simpa, rfl⟩, _, h, b, rfl⟩; ext1; simp
