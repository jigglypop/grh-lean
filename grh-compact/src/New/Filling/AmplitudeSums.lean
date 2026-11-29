import New.Filling.UnipotentCovolume

/-! Part of: Second moment of the Poincaré series with constant one (see New.Filling.Moments).

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Blocks of the unfolded moment: convergence, cut, weight change, moves, identity term. -/

open NumberField MeasureTheory Measure Complex ENNReal Classical Finset Fintype

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}

attribute [local simp] mul_assoc SMul.smul
variable {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : IsUnimodularHaar ν]

instance : SigmaFinite (orbitMeasure ν (@volume 𝔰.G₁ _)) :=
  .withDensity_of_ne_top ((epsilon_spec h.out).ae_lt_top.mono (by order))

lemma measurePreserving_pi_orbitMeasure {P} [Fintype P] :
  MeasurePreserving (fun p ↦ (p.2 · |>.1) * p.1) (.prod (.pi fun _
  ↦ orbitMeasure ν volume) (.pi fun _ ↦ ν)) (@volume (P → 𝔰.G₁) _) := (measurePreserving_pi _ _
  fun _ ↦ measurePreserving_orbitMeasure).comp (measurePreserving_arrowProdEquivProdArrow ..).symm

variable [σ : Side]

noncomputable instance : Fintype S.GRes := .ofFinite _

lemma besselFn_mul_of_mem_classUnip {c} (u : S.classUnip c) y : S.besselFn (S.ratToInf u * y) =
  S.besselFn y := have := u.2
  by simp_all [classUnip, besselFn_ratToInf_mul,
    unipotentChar_eq_of_mem_principalLevel (one_mem _) _ c.out]

variable [StablyUnram E] [S.IsAdmissible] (T c s c')

omit [Side] in
lemma lintegral_classCutoff_mul_prod {w : _ → _} (hm : ∀ v, Measurable (w v)) (hU : ∀ v,
  besselU.FixesLeft (w v)) c : ∫⁻ y, S.classCutoff c y * ∏ v, w v (y v) =
  .ofReal S.unipCovolume * ∏ v, ∫⁻ y, w v y ∂besselQuotMeasure := by simp (disch := measurability)
  [← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar).lintegral_comp, lintegral_prod, Pi.mul_def,
  hU, lintegral_mul_const, lintegral_classCutoff_eq_unipCovolume, lintegral_pi_prod]

/-- Under `Filling.IsAdmissible`, for the full or cut W and γ over the terms of T over (c, s, c'):
∑β_c'(γ⁻¹y)∏_v‖W_v((γ⁻¹y)_v)‖ is bounded in y, and amplitudes converge absolutely. For fixed
c, s, ∑_{c',γ}∫β_c(y)β_c'(γ⁻¹y)‖kernel − cut kernel‖dy ≤ νb^(−k³f)/2. Here β_c =
`Filling.classCutoff` c and ν = `Filling.unipCovolume`. -/
lemma amplitudeAbs_lt_top_and_cut_le : let X d := T ∩ S.termsOver c s d; (∀ c',
    (∃ M : NNReal, ∀ y, ∑' γ : X c', S.classCutoff c'
    ((S.ratToInf γ)⁻¹ * y) * ∏ v, ‖(S.besselSys v).W σ (((S.ratToInf γ)⁻¹ * y) v)‖ₑ ≤ M) ∧ ∑' γ :
    X c', S.amplitudeAbs c c' γ < ∞) ∧ ∑' (d) (γ : X d), ∫⁻ y, S.classCutoff c y * S.classCutoff d
    ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel γ y - S.besselKernel (σ := .cut) γ y‖ₑ ≤
    .ofReal (S.unipCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := S.of_size_bounds <| by
  intros; rename_i X; obtain ⟨⟨r, k⟩, f⟩ := S.pow_le_k.dest, S.k_le_f
  choose A m hm hU hW hA _ l using (S.besselSys · |>.tail.exists_majorant)
  let Q (z : InfinitePlace E → 𝔰.G₁) := Set.univ.pi fun v ↦ {g | InCut (z v * g) S.b}
  have R {z} : MeasurableSet (Q z) := .univ_pi (by measurability)
  choose! u a b using fun {d z g} (h : (Q z).indicator (fun _ ↦ S.classCutoff d z * 1) g ≠ 0) ↦
    exists_classUnip_mul_mem_boxedPoints d (Set.mem_of_indicator_ne_zero h · ⟨⟩)
  have n y := lintegral_mono (μ := .pi m) fun g ↦ tsum_classCutoff_box_le (V := ⊤) (y' :=
    y) Sigma.subtype_ext (fun (p : Σ d, X d) h ↦ ⟨.mul p.2.2.2 (.inv (a h).2), by simp [a h], by
    simpa using! b h, Set.indicator_le_self _ _ g⟩) (by simp)
  simp (disch := fun_prop (disch := tauto)) only [Q, pi_pi, mul_one, lintegral_const,
    lintegral_indicator_const R, lintegral_tsum, ENNReal.tsum_sigma'] at n
  have o {n} := one_le_ofReal.2 (one_le_pow₀ (n := n) ‹_›)
  grw [← hA] at n
  have e τ (y : _ → _) := prod_mono' fun v ↦ hW v τ (y v)
  simp [↓prod_mul_distrib, prod_ite] at e
  have h1 := lintegral_mono (μ := volume) fun y ↦
    mul_le_mul_right (n y) (S.classCutoff c y * ∏ v, A v (y v))
  simp (disch := fun_prop) only [← ENNReal.tsum_mul_left, lintegral_tsum, lintegral_mul_const,
    mul_mul_mul_comm _ _ (classCutoff ..), lintegral_classCutoff_mul_prod _ hU, pi_univ] at h1
  grw [mul_comm, mul_mul_mul_comm, ← prod_mul_distrib, l, prod_mul_distrib, prod_const,
    ← Nat.cast_prod, ← Fintype.card_pi] at h1
  have p γ y := have q τ := mul_le_mul' (e τ y) (e τ ((S.ratToInf γ)⁻¹ * y))
    (mul_le_iff_le_inv (one_pos.trans_le o).ne' ofReal_ne_top).1 ((add_le_add (q σ)
    (q .cut)).trans' (byCases (by
    simp_rw [mul_mul_mul_comm _ (univ.prod _), ← mul_add, ← enorm_besselKernel]
    grw [← pow_add, ← enorm_sub_le, ← le_self_pow o ·])
      (by cases σ <;> simp +contextual [besselKernel, besselFn])))
  use fun c' ↦ ?_, ?_; grw [← ENNReal.le_tsum c', ← le_mul_of_one_le_left' (one_le_pow₀ o)] at *
  simp_rw [amplitudeAbs, enorm_besselKernel]; grw [e, e, e, n, h1]
  use ⟨_, fun _ ↦ (coe_toNNReal ?_).ge⟩ <;> finiteness
  grw [p]; simp (disch := finiteness) only [mul_left_comm _ (_⁻¹ * _), ← two_mul,
    ← mul_assoc _⁻¹, lintegral_const_mul', ENNReal.tsum_mul_left]
  grw [h1]
  simp (disch := finiteness) [le_ofReal_iff_toReal_le, field, -Fintype.card_pi]
  grw [IsAdmissible.card_besselCoord_le, ‹2 ≤ S.b›]
  simp [← pow_mul, ← pow_add, ← k]
  gcongr; lia

variable {T} (hT : S.IsStable T)
include hT

omit σ hT

