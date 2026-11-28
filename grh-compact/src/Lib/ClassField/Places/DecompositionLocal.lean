import Lib.ClassField.Places.FrobeniusOnRoots

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Places from p-adic embeddings; decomposition group is Galois group of the completion.
Decomposition field is local; normalised valuation; index equals e·f in towers. -/

open Valued Valuation MulSemiringAction Classical Fact

/-- A number field K together with a chosen embedding into the fixed algebraic closure `Ω`
of ℚ, given as an algebra structure. -/
class EmbeddedNumberField K [Field K] extends NumberField K, Algebra K Ω

instance {K} [Field K] [NumberField K] [Algebra K Ω] : EmbeddedNumberField K where

variable {K} [Field K] [EmbeddedNumberField K] (v : FinPlace K) (p) [f : Fact (Nat.Prime p)] (Γ)
  [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] (A : ClosurePlace)
  [a : Algebra (LocField v) (PadicAlgCl p)] (j : Ω →+* PadicAlgCl p)

/-- The map K_v → ℚ̄_p is continuous and pulls the valuation ring back to that of K_v; j: Ω →
ℚ̄_p agrees with it on K and pulls the valuation ring back to A. -/
structure IsPadicAt where
  continuous : Continuous a.algebraMap
  valRingBelow_eq : valRingBelow _ (intQpBar p) = LocInt v
  comap_eq : (intQpBar p).comap j = A
  map_algebraMap x : j (algebraMap K Ω x) = a.algebraMap (algebraMap K _ x)

/-- The decomposition group of A acts on ℚ̄_p as Gal(ℚ̄_p/K_v), K_v → ℚ̄_p is continuous and
induces 𝓞_v, and j: Ω → ℚ̄_p is an equivariant K-embedding inducing A. -/
class IsCompletionEmb extends MulSemiringAction (decompGroup Γ A) (PadicAlgCl p),
  IsLocalGalois (decompGroup Γ A) (LocField v)
  (intQpBar p), IsPadicAt v p A j where equivariant (g : decompGroup Γ A) x : j (g • x) = g • j x

variable {v p A}

lemma isPlaceOver_placeOfEmb : IsPlaceOver ((intQpBar p).comap j)
  (placeOfEmb (j.comp (algebraMap K Ω))) := by simp [IsPlaceOver, val_comap_lt_one]

/-- For Ω an algebraic closure of ℚ, every valuation subring A in which p has valuation below 1
is the preimage of the integers of ℚ̄_p under some embedding Ω → ℚ̄_p. -/
lemma exists_comap_intQpBar_eq (h : A p < 1) : ∃ e, (intQpBar p).comap e = A :=
  (exists_rat_place_of_prime out).rec fun _ ⟨_, _, H⟩ ↦ ((H _ (valuation_comap_intQpBar_lt_one
  ofNonempty)).exists_smul Gal(Ω/ℚ) (H _ h)).rec fun _ e ↦ ⟨.comp .., smul_eq_comap.symm.trans e⟩

/-- Let K_v embed continuously in Q̄_p, with its integers induced, and j : Ω → Q̄_p extend this
on K. Then the decomposition group of the place induced by j acts on Q̄_p, compatibly with
j, as the Galois group of Q̄_p over K_v. -/
lemma nonempty_isCompletionEmb_of_isPadicAt (H : IsPadicAt v p A j) :
  Nonempty (IsCompletionEmb v p Γ A j) := have := continuousSMul_of_algebraMap _ _ H.1
  let C := a.2.fieldRange.toIntermediateField
    (a.linearMap.range.closed_of_finiteDimensional.closure_eq.le <|
    padic_mem_topologicalClosure a.2.fieldRange ·)
  (exists_inducesPlace K Γ H.3).rec fun J ⟨⟨_, e⟩, o, r⟩ ↦ let := compHom ..
    ⟨{ this, H, isGalois_iff_isGalois_bot.1 (.tower_top_intermediateField C),
      isLocalGalois_localFieldOf o
      with commutes.1 g y _ := by simpa [a.smul_def] using .inl ((v.denseRange_algebraMap K).eq
            (by simp [← H.4, e]) (H.1.const_smul _) ..), dvr := H.2 ▸ inferInstance
           finite_residue := H.2 ▸ inferInstance, isInvariant.1 _ h :=
             (fixedFieldOf_fixingSubgroup C).le fun ⟨g, G⟩ ↦
             ((r g).2 (H.4 · ▸ G ⟨_, _, rfl⟩)).rec (by bound), equivariant := (symm ∘' e ·) }⟩

lemma IsPadicAt.residueCard_eq (H : IsPadicAt v p A j) : _root_.residueCard (LocField v)
  (intQpBar p) = v.q := by rw! [_root_.residueCard, H.2]; apply card_ResField

lemma IsPadicAt.isUniformiser_iff {π : LocField v} (H : IsPadicAt v p A j) :
  IsUniformiser (intQpBar p) π ↔ Valued.v π = .exp (-1) :=
  isUniformiser_iff_of_isEquiv ((isEquiv_iff_valuationSubring ..).2 H.2) ⟨_, v_uniformizer _⟩

/-- If the valuation subring A of an algebraic closure Ω of the number field K lies over v,
there are a prime p, a continuous embedding K_v → ℚ̄_p and an equivariant K-embedding Ω →
ℚ̄_p inducing A, the decomposition group acting as Gal(ℚ̄_p/K_v) (`IsCompletionEmb`). -/
lemma IsPlaceOver.exists_isCompletionEmb (h : IsPlaceOver A v) :
    ∃ p f a j, Nonempty (IsCompletionEmb (f := f) (a := a) v p Γ A j) := by
  choose p _ _ l P using v.1.exists_prime_and_absNorm_eq_pow
  have := mk P.1; obtain ⟨j, rfl⟩ := exists_comap_intQpBar_eq (h.valuation_natCast_lt_one_iff.2 l)
  obtain ⟨φ, a, b, c⟩ := (isPlaceOver_placeOfEmb j).unique h ▸ exists_placeOfEmb_extension _
  algebraize [φ]
  grind [nonempty_isCompletionEmb_of_isPadicAt Γ j ⟨a, SetLike.ext (by simpa using! c.2 · 1), rfl,
    symm ∘' b⟩]

variable {G R M} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

variable [Ring R] [Module R M] (c : ∀ g k, x (g * k) = x g + a g • x k)
include c

omit c

namespace IsPlaceOver

open NumberField Pointwise Rat Units DiscreteUnits Ideal WithZero IsLocalRing RingHom Valuation
variable (Γ : _) {K :
  _} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K] [MulSemiringAction Γ Ω]
  [IsProGalois Γ K Ω] {A : ClosurePlace} {v : FinPlace K} (h : IsPlaceOver A v)
include h

/-- Let A lie over v and F be the fixed field of its decomposition group D. Then D is the
absolute Galois group of the henselian local field F, whose residue field has N v elements,
and uniformisers of K at v remain uniformisers in F. -/
lemma decompGroup_spec : IsLocalGalois (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A ∧
  residueCard (fixedFieldOf (decompGroup Γ A)) A = v.q ∧ ∀ {π : Kˣ}, IsUniformiser A π.1 →
  IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).1).1 := by
  let ⟨p, _, _, j, ⟨F⟩⟩ := h.exists_isCompletionEmb Γ
  let φ := comp F.ringEquivFixedPoints.symm.toRingHom (j.restrict (fixedFieldOf (decompGroup Γ A)) _
    fun _ e ↦ (by simp [← F.4, e ·]))
  have c x : φ (Algebra.cast x) = _ := RingHom.injective _ (.trans (by aesop) (F.map_algebraMap x))
  obtain ⟨O⟩ := (by ext; simpa [← F.comap_eq, φ] using! congr(φ _ ∈ $F.valRingBelow_eq) :
    valRingBelow _ A =
    (Valued.v.comap φ).valuationSubring), (⟨(v.valuation_exists_uniformizer K).imp'
    Algebra.cast (by simp_all [v_algebraMap_eq_valuation])⟩ : (Valued.v.comap φ).IsNontrivial)
  have s : ((residue _).comp (φ.restrict _ _ O.le) ·).Surjective := (algebraMap_ResField_surjective
    v).forall.2 (⟨⟨_, algebraMap_ringOfIntegers_mem _ ·⟩, congr(residue _ ⟨$(c _), _⟩)⟩)
  have q := ker_eq_maximalIdeal _ s ▸ (quotientKerEquivOfSurjective s).1
  use ⟨(·.2), O ▸ inferInstance, .of_equiv _ q.symm⟩, card_ResField v ▸ Nat.card_congr
    q, by simp; grind [isUniformiser_iff_of_isEquiv ((isEquiv_iff_valuationSubring ..).2 O),
    v_algebraMap_eq_valuation, comap_apply, isUniformiser_iff]

lemma exists_uniformiser : ∃ π : Kˣ, v.valuation K π = exp (-1) ∧ IsUniformiser A (π.map (algebraMap
  K (fixedFieldOf (decompGroup Γ A))).1).1 := have ⟨π, e⟩ := v.valuation_exists_uniformizer K
  ⟨mk0 π (by grind [exp_pos]), e, (h.decompGroup_spec Γ).2.2 (h.isUniformiser_iff.2 e)⟩

lemma ordRat_fixedFieldOf_decompGroup : ordRat (fixedFieldOf (decompGroup Γ A)) A =
  ordRat K A := have ⟨_, c, d⟩ := h.exists_uniformiser Γ
  by delta ordRat; congr!; use (· _ ∘ @(h.decompGroup_spec Γ).2.2 ·), (fun _ a ↦
    ((a _).1 d.val_lt_one).antisymm ((d _).1 a.val_lt_one) ▸ · _ (h.isUniformiser_iff.2 c))

lemma exists_isFrob : ∃ φ : Γ, IsFrob A v.q φ :=
  (h.decompGroup_spec Γ).rec fun L e ↦ L.frobenius_spec.1.rec (⟨·, e.1 ▸ ·⟩)

variable {Γ}

lemma ordRat_ofBase (x : Kˣ) : ordRat K A (ofBase Γ Ω (.ofMul x)) = -(v.valuation K x).log :=
  (h.exists_uniformiser Γ).rec fun π H ↦ by simpa [h.ordRat_fixedFieldOf_decompGroup Γ] using
  ((H.2.val_pow_eq_iff_mul_ordRat (h.decompGroup_spec Γ).1 1
  (-_)).1 (by simpa using! h.isEquiv.eq_iff (s := π ^ (-_ :)).2 (by aesop)))

/-- Let U ≤ Γ be open, with field L, and A lie over v and w, of ramification index e, residue
degree f. Then [Dec(A) : U ∩ Dec(A)] = ef; Ine(A) ≤ U gives e = 1; Dec(A) ≤ U gives q_w =
q_v, ord_L = ord_K. -/
lemma ramification_in_tower (U : Subgroup Γ) [O :
  Fact U.IsOpen] {L} [Field L] [EmbeddedNumberField L]
  [IsProGalois U L Ω] [Algebra K L] [IsScalarTower K L Ω] {w : FinPlace L} (h' : IsPlaceOver A w) :
  let e := w.1.ramificationIdx (𝓞 K); (decompGroup Γ A ≤ U → w.q = v.q ∧ ordRat L A = ordRat K A) ∧
  (inertiaGroup Γ A ≤ U → e = 1) ∧ U.relIndex (decompGroup Γ A) = e * w.1.inertiaDeg (𝓞 K) := by
  obtain ⟨⟨G, ⟨a⟩⟩, ⟨π⟩⟩ := h.decompGroup_spec Γ, h.exists_uniformiser Γ,
    LiesOver.mk congr($(h.unique h'.isPlaceOver_below).1)
  obtain ⟨_, _, ⟨⟨n, ⟨q⟩⟩⟩⟩ := (G.of_finite (id ⟨U.subgroupOf _, O.1.preimage_val⟩)).2.1
  erw [← (fixedFieldOf (U.subgroupOf _)).copy_eq (fixedFieldOf (decompGroup U A)) (by aesop), a,
    (h'.decompGroup_spec U).2.1, FinPlace.q,
    h.ordRat_fixedFieldOf_decompGroup Γ, h'.ordRat_fixedFieldOf_decompGroup U,
    ← absNorm_pow_inertiaDeg v.1, Nat.pow_right_inj v.one_lt_q] at *
  cases by simpa [*, h.ordRat_ofBase, ← v.valuation_liesOver L, ramificationIdx'_eq_ramificationIdx,
    v.3] using (congrArg _ (ext (u := (ofBase Γ Ω (.ofMul π)).1)
      (IsScalarTower.algebraMap_apply ..))).trans (h'.ordRat_ofBase (Γ := U) (π.map _))
  exact ⟨(by simp_all [U.subgroupOf_eq_top.2 ·]), q ▸ by tauto⟩
