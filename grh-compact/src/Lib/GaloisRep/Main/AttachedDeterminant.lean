import Lib.PadicHodge.Characters.LocalCharacters
import Lib.ClassField.Grunwald.Grunwald
import Lib.GaloisRep.BaseChange.BaseChangeEigenchar
import Lib.Weil.DualPair.PairSumNegation

/-! Known result: Grunwald–Wang theorem in prime exponent. It is proved here for prime exponent over
a totally complex field, and the character also agrees with the given one on units at all primes of
degree above one. A CM extension of prime degree with prescribed tame completion at a split place
follows. Source: Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an
effective version, arXiv 1401.0389 (2014).

Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Field cut out by χχ^c is CM of prime degree, with norm-detecting character. CM extension
of prime degree with prescribed tame completion at a split place. Auxiliary quadratic CM extension
containing imaginary quadratic field, split at given places. Local properties descend from the
base-changed form's representation to the original one. Determinant of an attached Galois
representation is the avatar of the twisted central character. -/

section

open NumberField Ideal Algebra ComplexEmbedding Subgroup QZChar QZ FractionalIdeal RingOfIntegers
section
variable {E} [Field E] [EmbeddedNumberField E] [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- The extension of the CM field E inside Ω cut out by the character g ↦ χ(g) + χ(g^c), that
is, the fixed field of its kernel. -/
noncomputable abbrev QZChar.stepField := fixedFieldOf (ker (symmetrise χ))

instance : IsCMField (stepField χ) := isCMField_of_forall_exists_conj E fun y ↦ ⟨⟨_, (cmConj_cmConj
  _ ▸ congr(cmConj $(y.2 ⟨_, add_eq_zero_symm <| congr(χ.1 $(conjGal_conjGal _) + _).trans ·.2⟩)))⟩,
  (lift_comp_algebraMap Ω · ▸ let J := lift Ω _; (exists_smul_emb_eq _ (J.comp cmConj) (star J) (by
    ext; simpa using map_star_complex (J.comp _) _)).rec fun g h ↦ (y.2 ⟨g, map_mul_eq_one (toHom χ)
    (mul_eq_one_symm (by ext; simp_all [← J.injective.eq_iff, conjGal]))⟩ ▸ h y :))⟩

end

open InfinitePlace in noncomputable instance {E} [Field E] [EmbeddedNumberField E] [CMType E]
    (χ : QZChar Gal(Ω/E)) : CMOver E (stepField χ) where
  Φ u := let e := u.embedding
    ite (e.comp (algebraMap ..) = Φ (u.comap (algebraMap E _))) e (star e)
  mk_Φ := by aesop
  mem_type_iff := by grind [embedding_mk_eq, Φ_eq_or, comap_mk, conjugate_comp, star_star]

variable {E} [Field E] [EmbeddedNumberField E] [IsCMField E] (χ : QZChar Gal(Ω/E))

instance [h : StablyUnram E] : StablyUnram (stepField χ) :=
  ⟨_, h.1.choose_spec.map_of_injective (algebraMap ..).injective⟩

open IsDedekindDomain HeightOneSpectrum Nat ZMod decompGroup QuadField algebraMap

attribute [local simp] QZChar.comap mul_mem_right mul_mem_left two_smul neg_eq_self NeZero.ne

/-- For E stably unramified, n ≠ 0, some χ gives a step E' ⊃ ℚ(√−D), split above n. With N =
G_{E'} ∩ ker χ: G_E = NH if H contains inertia at all x ∤ n of small norm; at w ∣ n, G_w
fixes E', and χ kills I_w, and G_w if w is split. -/
axiom exists_quadratic_step :
    ∀ (E : Type) [inst : Field E] [inst_1 : EmbeddedNumberField E] [inst_2 : NumberField.IsCMField E] [StablyUnram E] (n : ℕ),   n ≠ 0 →     ∃ (χ : SubmoduleElem (M := Gal(Ω/E) → QZ) (QZChar Gal(Ω/E))),       let E' : IntermediateField E Ω := QZChar.stepField χ;       have U : Subgroup Gal(Ω/E) := QZChar.ker (QZChar.symmetrise χ);       have N : Subgroup Gal(Ω/E) := U ⊓ QZChar.ker χ;       ∃ (D : ℕ) (x : HasQuadSubfield D ↥E'), IsStep (↥E') (QZChar.ideleChar χ) ∧ (∃ (m : ℕ), ∀ (H : Subgroup Gal(Ω/E)), inertiaAbove {x : FinPlace E | (↑n : NumberField.RingOfIntegers E) ∉ IsDedekindDomain.HeightOneSpectrum.asIdeal x ∧ FinPlace.q x ≤ m} ⊆ (↑H : Set Gal(Ω/E)) → ∀ (g : Gal(Ω/E)), ∃ h ∈ H, g * h ∈ N) ∧ (∀ (u : FinPlace ↥E'), (↑n : NumberField.RingOfIntegers ↥E') ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal u → IsSplitPrimeToDisc (d := D) (FinPlace.below (↥(QuadField D)) u)) ∧ ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w → (↑n : NumberField.RingOfIntegers E) ∈ IsDedekindDomain.HeightOneSpectrum.asIdeal w → decompGroup Gal(Ω/E) A ≤ U ∧ inertiaGroup Gal(Ω/E) A ≤ N ∧ (FinPlace.IsSplit w → decompGroup Gal(Ω/E) A ≤ N)

end

open Finset Matrix Fintype Filter Representation

attribute [local simp] smul_smul map_smul' _root_.zpow_mul scalarFin coe_divStar

/-- For r attached to a rank n eigenform f, det r is the avatar of an algebraic Hecke character
θ of explicit type; at split w, θ_w gives eigenvalues of unit scalars on f, and (−1)^n Q(0)
at uniformisers, Q a Hecke polynomial of f. -/
lemma Attached.exists_det_eq_avatar {E n} [Field E] [Fintype n] [CMType E] {κ ℓ}
    [ThePrime ℓ] [PadicIso ℓ] [Algebra E Ω] {f P} {r : GalRep ℓ E n} (hr : Attached P r) (hf : f ∈
  (stdSpace E n).forms κ) (he : IsEigenform f P) : ∃ θ : AlgHeckeChar E, (∀ σ, θ.1.2.toAdd σ =
  (if σ = Φ (.mk σ) then 1 else -1) * (card n * κ.2 (.mk σ) + ∑ i ∈ .range (card n),
  i * κ.1 (.mk σ) i) - (card n).choose 2) ∧ (∀ w (hw : star w ≠ w) x, (Valued.v x.1 = 1 → ∀ {c : ℂ},
  rightRegular ℂ _ _ (atSplit hw (.scalar n x)) f = c • f → θ.1.1 (locIdele w x) = c) ∧
  (Valued.v x.1 = .exp (-1) → ∀ {Q}, HasHeckePolyAt f w hw Q → θ.1.1 (locIdele w x) =
  (-1) ^ card n * Q.coeff 0)) ∧ ∀ g, (r g).1.det = AlgHeckeChar.avatar θ g := by
  let z := (scalarFin (E := E) n).comp divStar.1
  choose χ _ e using
    exists_monoidHom_extend (.domRestrict (.fst _ ℂˣ) (Subgroup.mk ⟨⟨{p | rightRegular ℂ _ _ (z p.1)
    f = p.2 • f}, by simp_all [mul_comm]⟩, by simp⟩ (by simp_all))) (.domRestrict
    (.snd ..) _) ⊥ fun a e ↦ Units.ext ((smul_left_inj he.1).1 (a.2.symm.trans (by simp_all)))
  have h x c (h : rightRegular ℂ _ _ (z x) f = c • f) : (χ x).1 =
    c := congr($(e ⟨(x, .mk0 c fun _ ↦ by
      simp_all [IsEigenform, ← inv_apply_eq_iff, eq_comm]), h⟩).1)
  refine ⟨IsHeckeOfType.toAlgebraic (k := -2 * (card n).choose 2) (by simp; lia)
    ⟨((rightStab f).comap z).isOpen_mono (e ⟨⟨·, 1⟩, by simpa using! funext ·⟩) (hf.1.preimage
    ((U.isClosedEmbedding_mat (by simp)).continuous_iff.2 (.matrix_diagonal (by simp; fun_prop)))),
    fun x ↦ ?_⟩, congrFun (toAdd_ofAdd _), (and_iff_left_of_imp fun H g ↦ ?_).2 fun w hw x ↦ ?_⟩
  · simp [← prod_mul_distrib, -neg_add_rev, ← two_mul, ← mul_zpow, div_pow, sq (Φ _ _),
      ← Complex.conj_mul', mul_div_mul_right, h (principalIdele x) _ (by simp [funext_iff, fun g ↦
              (Subtype.ext (by ext; simp [z, mul_comm, division_def]) : g * z (principalIdele x)
      = stdEmbFin (U.of (by simp) ((x.1 / star x.1) • 1) (by simp)) * g), stdSpace_weightRep_apply,
              hf.2 _, weylRep, Units.smul_def, schur_smul, @starRingEnd_apply E,
              ← prod_mul_distrib, ← zpow_add₀, ← zpow_natCast, ← _root_.zpow_mul]; tauto)]
  · exact (det_eq_sign_charpoly_coeff _).trans (tendsto_nhds_unique
      ((hr.tendsto_charpoly_coeff ..).const_mul _)
     ((tendsto_mostFrobeniiAt (AlgHeckeChar.avatar _ · |>.1)).congr' (mem_inf_of_left
      ((AlgHeckeChar.eventually_avatar_frob _).mp (eventually_mostFrobenii he.2 fun y a e ↦ e.trans
      (by simpa [heckeCoeff] using congr(ιℓ $((H ..).2 (v_uniformizer _) (a y.prime_q).2))))))))
  have h := (Subtype.ext (Units.ext (by simp [z]; simp [atSplit, ← map_inv, locGL, locIdele, ←
    diagonal_one, star_eq_conjTranspose])) : z (locIdele w x) = atSplit hw (.scalar n x)) ▸ h _
  exact ⟨(by simp [·, h · ·]), fun hx _ ⟨m, _, _, ht⟩ ↦ by simp [*, h _ (by erw [← ht,
    ← heckeSplit_dual hw 0 _ m hx (zero_add _).symm, heckeGL_zero (by rwa [← mem_sphericalAt_iff,
    sphericalAt, maxCompactAt, Gf.supportedOn_star])]), ← Complex.ofReal_pow, field, ← pow_mul']⟩
