import Lib.GaloisRep.LocalGlobal.TameExponent
import Lib.GaloisRep.Main.SeedRepresentation
import Lib.GaloisRep.Main.AttachedDeterminant

/-! Known result: Galois representations attached to forms on definite unitary groups. For the
standard definite form and a CM field with enough roots of unity, Hecke polynomials are l-adically
close to characteristic polynomials at most Frobenius elements and kill Frobenius at spherical split
places. The proof uses l-adic limits, one quadratic descent and theta lifts for even rank, with no
eigenvariety or patching. Source: Chenevier, Harris, Construction of automorphic Galois
representations II, Camb. J. Math. 1 (2013), Thm 3.2.3; with Labesse, Changement de base CM et
séries discrètes (2011), Cor. 5.3, and Barnet-Lamb, Gee, Geraghty, Taylor, Potential automorphy and
change of weight (2014), Thm 2.1.1.

Known result: ℓ-adic avatar of an algebraic Hecke character and its local behaviour. Existence is
given over totally complex fields. For the CM fields used here, the behaviour at places above ℓ is
read from the rank-one case of the Galois representations built in this file
(`sphericalCompat_of_odd`) rather than from Lubin–Tate theory. Source: J.-P. Serre, Abelian ℓ-adic
representations and elliptic curves, 1968, II–III (locally algebraic = Hodge–Tate, Tate's theorem);
B. Conrad, Lifting global representations with local properties, App. B (crystalline case).

This file: Galois representations for all eigenforms of odd rank, by l-adic limits of seeds. Descent
of the Galois representation along quadratic steps, replacing the patching lemma. Local-global
compatibility of l-adic avatars of algebraic Hecke characters at all finite places. -/

open Matrix Polynomial Filter Finset Metric Nat Gf NumberField Ideal Subgroup Module.End

attribute [local simp] offPartComap

/-- Odd rank, by descent along one quadratic step (no patching). The representation
of step `0` is conjugate to that of each later step where both are defined; it is extended by `1`
on the elements `K` that all later steps kill, and inertia groups lie in `K`.

Known result: Galois representations attached to forms on definite unitary groups. -/
axiom sphericalCompat_of_odd {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [EmbeddedNumberField E]
  [CMType E]
  [StablyUnram E] {a} (ha : Odd a) w : SphericalCompat E (Fin a) a w

/-- For a stably unramified CM field E, the ℓ-adic avatar μ of an algebraic character θ of type
n satisfies the local clauses `AvatarCompatAt` (finite type, jumps, killing polynomials in
degrees 0 and 1) at every place A above every finite place w.

Known result: ℓ-adic avatar of an algebraic Hecke character and its local behaviour. -/
lemma avatarCompatAt_of_stablyUnram {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E]
  [EmbeddedNumberField E] {w : FinPlace E}
  [NumberField.IsCMField E] [StablyUnram E] θ : AvatarCompatAt w θ := fun A hA ↦ by
  wlog hw : w.IsSplit generalizing E
  · choose χ _ _ _ _ S H using exists_quadratic_step E _ w.one_lt_q.ne_bot
    let j : Gal(Ω/QZChar.stepField χ) →* _ := AlgEquiv.restrictScalarsHom E
    obtain ⟨a, c, u, hu, rfl⟩ := (H hA w.1.absNorm_mem).1,
      isOpenEmbedding_galois_restrict j (by tauto), hA.exists_above (L := QZChar.stepField χ)
    have k := (hA.split_completely a u rfl).1
    refine have T :=
        local_clauses_of_retract 1 _ (by simp) (by tauto) c Filter.univ_mem ?_ (one_mul 1)
      (this θ.baseChange hu (S u (k ▸ u.1.absNorm_mem)).star_ne).imp T.1 (.imp (T.2.1 (by simp))
        fun c s m l t ↦ (c (.ofRingEquiv (·.2 ⟨_, a (inv_mem t.1)⟩)) m l (by rwa [k])).elim fun y
        ⟨o, e, p⟩ ↦ ⟨_, by simp [v_localNorm (f := 1), *], (hu.localArtin_adeleNorm j).1 e,
      by simpa [← adeleNorm_locIdele] using! T.2.2 _ ⟨⟩ p⟩)
    simp; refine (dense_of_mostFrobenii (eventually_mostFrobenii
      (eventually_notMem_star_notMem ℓ {u}) fun y l ↦ (y.isPlaceOver.exists_localArtin_eq
      y.isFrob 1).elim fun z e ↦ ?_)).induction (fun _ ↦ id) (by apply isClosed_eq <;> fun_prop)
    erw [AlgHeckeChar.avatar_localArtin _ y.isPlaceOver (.inl l.2.2) e.2, θ.1.1.comp_apply,
      adeleNorm_locIdele, θ.avatar_localArtin y.isPlaceOver.isPlaceOver_below _
      ((y.isPlaceOver.localArtin_adeleNorm j).1 e.2)]; simp [l]
  have : CMType E := {}
  let ⟨v, o⟩ := (((Northcott.finite_le (h := FinPlace.q) (2 ^ Module.finrank ℚ E)).insert w).insert
    (star w)).exists_notMem
  let k s := ite (inducedPrime s = w) (θ.1.2.toAdd s) (-θ.1.2.toAdd (star s))
  have e : levelSpace ((stdSpace E (Fin 1)).formTranslation (0, k ∘ Φ)) _ ≃ₗ[ℂ] _ :=
    freeLevelEquiv _ _ _ (classAut_eq_bot (w := ![v]) (by simp [·.ext_iff]) (by aesop) le_rfl)
  obtain ⟨f, ⟨-, P, hP⟩, -⟩ := have := e.symm.finiteDimensional; not_forall₂.1
    (Submodule.nontrivial_iff_ne_bot.1 e.nontrivial <| eq_bot_mono (levelSpace_anti
      (.trans (by simp) inf_trivialOn_le_levelOf) |> (le_span_isSphericalOff (S := {v}) _ · (by
    intros; apply_rules [heckeSplit_mem_levelSpace, levelSpace_le_sphericalAt, levelOf_le_Kf]))) <|
      Submodule.span_eq_bot.2 ·)
  have he : IsEigenform _ P := ⟨hP.1,
    (eventually_notMem_star_notMem 1 {v}).mono (by grind [IsSphericalOff, isSplit_of_q_prime])⟩
  obtain ⟨hP, ⟨r, hr⟩, hS⟩ := hP.2.2 w hw (by aesop) (by aesop),
    sphericalCompat_of_odd odd_one w f.2 he
  obtain ⟨⟨t, e⟩, ⟨a₁, b₁, c₁⟩, θ₁, h₁, H, D⟩ := by simpa [Polynomial.isMonicOfDegree_one_iff] using
    (hP.isMonicOfDegree he.1), (hS hr hP.1 A hA).imp_left isGoodAt_iff.1,
    hr.exists_det_eq_avatar f.2 he
  refine (local_clauses_twist A (by simp [← Matrix.ext_iff, by simpa using D])).elim fun T U ↦
    (avatarCompatAt_of_type_eq_zero (θ / θ₁) (fun σ h ↦ ?_) hA).imp (T a₁.1) (.imp (by
    convert U.2.1 b₁ ·; simp [jumps, Multiset.range, *]; lia) fun c ↦ ?_)
  simp [h₁]; grind [Φ_eq_or σ, congr(inducedPrime $(NumberField.IsCMField.isConj_complexConj E
    _)).trans (placeOfEmb_comp_star (ιℓ.toRingHom.comp _))]
  peel c with s m hm hs x v _ k
  refine U.2.2 (.of_dvd ?_ (Polynomial.dvd_iff_isRoot (a :=
    ιℓ (θ₁.1.1 (locIdele w x))).2 (by simp))) k
  interval_cases m
  simpa [(H w hw x).1 v (hP.1 ⟨_, by simp [mem_intGL, mem_LocInt, v]⟩)] using a₁.2 _ (inv_mem hs)
  simpa [(H ..).2 v hP, e] using c₁ _ _ hP _ (pow_one w.q ▸ hs)
