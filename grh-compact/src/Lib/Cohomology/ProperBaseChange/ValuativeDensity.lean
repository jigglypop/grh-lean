import Lib.Cohomology.Etale.ConnectedComponents

/-! General lemmas of commutative and general algebra (textbook or folklore).

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated here. Such
a ring is recovered from the Witt vectors of its tilt, tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Faltings' toric towers and their Koszul complexes (known result; see
Lib.PadicComparison.ToricTower.CrystallineLines).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Proper functors and the Riemann-Zariski type space of places covering them. Homotopy
quotient by one endomorphism: Wang sequence and criterion via gamma minus one. Maps from perfect b
to the tilt equal maps from O_C tensor W(b). Perfect algebras, perfection, and the two-chart exact
sequence forcing f|g or g|f. A_inf-structures on tilted algebras; tensor with W(b) has no p-torsion.
Coefficients tensored with the maximal ideal of the tilt; the ideal is idempotent. Affine maps
surjective on valuation-ring points are covers: descent along v-covers. -/

noncomputable section

section

attribute [-simp] RingHomCompTriple.comp_apply

open Pi CategoryTheory CommRingCat IsLocalRing RingHom Ideal ResidueField Set algebraMap
variable {Z} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D} {F} [Field.{0} F]

/-- Z is proper over D: coincidence of two points is cut out by an ideal, and for one a ∈ Z(T)
each geometric point sending D into a valuation ring O comes from a through some T → O. -/
structure IsProperOver (s : Z ⟶ reprBy D) where
  diagonal_closed C x y : ∃ I, ∀ C' f, @Z.map C C' f x = Z.map f y ↔ I ≤ ker f.hom
  valuative_cover : ∃ T a, ∀ {K} [Field K] [IsAlgClosed K] (O : ValuationSubring K) z,
    (∀ d, baseRingMap (B := of K) s z d ∈ O) → ∃ u, @Z.map T _ (u ≫ ofHom O.subtype) a = z

/-- For α: D → P, a place: a prime q of P with a valuation ring O of the residue field κ(q) that
contains the image of D. -/
structure ResiduePlace where
  prime : PrimeSpectrum P
  valSubring : ValuationSubring prime.1.ResidueField
  base_mem d : ↑(α d) ∈ valSubring

namespace ResiduePlace

/-- For α: D → P, the product of the valuation rings O over all places (q, O) of
`ResiduePlace`. -/
abbrev prodValRing := of (∀ j : ResiduePlace α, j.valSubring)

variable {α} (s) (f : prodValRing α ⟶ C) (t : P) (j : ResiduePlace α)

/-- For a place j, the projection ring homomorphism from the product of all the valuation rings
to the valuation ring of j. -/
abbrev projRing : prodValRing α ⟶ of j.valSubring := ofHom (evalRingHom ..)

/-- For a place j=(q,O), the residue field κ(q) of the prime q of P. -/
abbrev PlaceField := j.prime.1.ResidueField

/-- The componentwise inclusion ∏ O → ∏ κ(q), both products over all places (q, O). -/
abbrev toFieldProd : prodValRing α ⟶ ⟨∀ j : ResiduePlace α, j.PlaceField⟩ := ofHom (algebraMap ..)

/-- For t∈P and a place (q,O), the element of O equal to 1 if the image of t in κ(q) lies in O,
and its inverse otherwise. -/
def denominator : j.valSubring := if h :
  ↑t ∈ j.valSubring then 1 else ⟨_, (j.valSubring.2 _).resolve_left h⟩

/-- For t∈P and a place (q,O), the element of O given by the image of t in κ(q) times the
denominator b(t). -/
def numerator : j.valSubring :=
  ⟨t * j.denominator t, by simp [denominator, apply_dite]; grind [zero_mem, one_mem]⟩

lemma isCoprime_denominator_numerator : IsCoprime (f (denominator t)) (f (numerator t)) :=
  .map ⟨1 - numerator t, 1, by ext; simp [numerator, denominator, apply_dite]; grind [zero_mem]⟩ _

/-- For Z proper over D, P absolutely flat with algebraically closed residue fields and ξ ∈
Z(P): a point z of Z over the product of the valuation rings of all places, agreeing with ξ
in the residue fields of P. -/
structure ValuativeLift (ξ : Z P) where
  point : Z (prodValRing (baseRingMap s ξ))
  map_point_eq : Z.map toFieldProd point = Z.map (ofHom (algebraMap ..)) ξ
  isProperOver : IsProperOver s
  absolutely_flat (a : P) : ∃ y, y * a * a = a
  isAlgClosed_residueField (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

/-- The space of places of z ∈ Z(∏O_j): maps f: ∏O_j → C, identified when they give the same point
f(z) and the same values (f a(t) : f b(t)), t ∈ P. -/
def placeSpace : PointFunctor := by use fun C ↦ ULift (Quotient ⟨fun f g : _ ⟶ C ↦ Z.map f z.1 =
  Z.map g z.1 ∧ ∀ t, f (numerator t) * g (denominator t) = g (numerator t) * f (denominator
  t), by constructor <;> intros <;> grind [!isCoprime_denominator_numerator, IsCoprime]⟩), fun k ↦
  ↾(⟨·.1.map' (· ≫ k) (by simp_all [← map_mul])⟩) <;> (repeat intro) <;> ext ⟨⟨⟩⟩ <;> rfl

variable {z} {R} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal] (x : placeSpace z C)

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

variable {z J B x}

end ResiduePlace

end

section

open CategoryTheory Function FreeAbelianGroup AddCommGrpCat
variable (C) {C'} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'} {U}

/-- For a category C, the product category C × Bℕ, where Bℕ is the one-object category whose
endomorphism monoid is the additive natural numbers. -/
abbrev TimesBNat := C × SingleObj (Multiplicative ℕ)

/-- The projection functor from the product category C × Bℕ to its first factor C. -/
abbrev TimesBNat.fst : TimesBNat C ⥤ C := .mk (·.1) (·.1)

open TimesBNat Abelian.Ext Comparison freeAb ShortComplex LongExactSeq MonoidalCategory
  CartesianMonoidalCategory AddChar
variable {C} (Y : TimesBNat C ⥤ Type 1)

end

section

open NeZero CategoryTheory Functor Function ConcreteCategory WittVector Perfection PadicTest CharP
variable {p} [ThePrime p]

/-- For a perfect O^♭-algebra b, the natural isomorphism Hom(b, S^♭) ≅ Hom(O_C ⊗_{A_inf} W(b),
S) of functors on p-adic tests S, sending f to θ∘W(f). -/
def homTiltIso {b : CommAlg _} [PerfectRing b p] : tilt ⋙ reprBy b ≅ algFunctor ⋙ reprBy
  ((wittFunctor ⋙ algBaseChange _) b) := isoOfAppBijective (whiskerLeft _ (pointMap (Y :=
  _ ⋙ algBaseChange _ ⋙ reprBy _) ⟨𝟙 _⟩) ≫ whiskerRight thetaIso.1 (reprBy _)) fun c ↦ by
  erw [← (Equiv.ulift.trans (algBaseChangeAdj.homEquiv ..)).comp_bijective,
    bijective_iff_existsUnique]
  rintro ⟨g : WittVector p b →+* c.ProdRing, k⟩
  let φ := constantCoeff.liftOfRightInverse (teichmuller p) .refl
    ⟨.comp (Ideal.Quotient.mk (.span {↑p})) g, by simp [cast_eq_zero, witt_reduction_spec OFlat]⟩
  have := @of_ringHom_of_ne_zero _ _ _ _ _ φ.domain_nontrivial b.3.2 p out _
  let ψ := Perfection.lift p b _ φ
  use ⟨ofHom ⟨ψ, (ψ.comp _).congr_fun (hom_ext p fun x ↦ by
    erw [← coeff_tiltMap _ (teichmuller p x).mk_fontaineTheta, ← k, map_teichmuller]
    rfl)⟩⟩, ext_apply (RingHom.congr_fun (witt_hom_ext (g := g) fun _ ↦ by
    erw [c.thetaIso_hom_one_tmul, map_teichmuller, fontaineTheta_teichmuller]
    exact teichmuller_spec fun _ ↦ ⟨_, rfl, by simp [← map_pow]⟩)), fun ⟨_⟩ h ↦ congr(⟨$(ext_apply
    (RingHom.congr_fun (hom_ext p fun x ↦ (@mk_fontaineTheta c.ProdRing ..).symm.trans
    (c.thetaIso_hom_one_tmul _ ▸ congr(⟦$h.1 (teichmuller p x)⟧)))))⟩)

/-- Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. -/
instance : tilt.Full := ⟨fun _ ↦ ⟨_, congr($((homTiltIso (b := .of ..).app
  _).toEquiv.injective congr(⟨$((thetaIso.1.2 _).trans (IsIso.hom_inv_id_assoc ..))⟩)).1)⟩⟩

instance : algFunctor.Faithful := ⟨congrArg hom⟩

instance : tilt.Faithful := .of_comp_iso thetaIso

end

section

open Algebra.TensorProduct AddMonoidAlgebra CategoryTheory CharP Fact Function Ideal PerfectClosure
  Polynomial TensorProduct Limits Ideal.Quotient

attribute [-instance] instCharZeroOfIsSemireal instCoeTCOfCoe

variable {p} (S) [CommRing.{0} S]

/-- The full subcategory of commutative S-algebras on which x ↦ x^p is bijective. -/
abbrev PerfectAlg [ThePrime p] := @ObjectProperty.FullSubcategory (CommAlg S) _ (PerfectRing · p)

variable {S} [ThePrime p] (b : PerfectAlg S) (h : (p : S) = 0) (B) [CommRing.{0} B] [Algebra S B]

instance : PerfectRing b.1 p := b.2

/-- The maximal ideal 𝔪 of the local ring O^♭. -/
abbrev MaxIdealFlat := ↥(IsLocalRing.maximalIdeal OFlat)

/-- The functor from p-adic tests to perfect O^♭-algebras sending S to its tilt S^♭. -/
def PadicTest.perfectTilt : PadicTest ⥤ PerfectAlg OFlat :=
  ObjectProperty.lift _ _ (·.isPerfectTorsionFree_tilt.1)

lemma isReduced_of_perfectRing : PerfectRing S p → IsReduced S :=
    ((isReduced_iff_pow_one_lt p out).2 fun _ _ ↦ ·.1.1 (by simpa [NeZero.ne]))

/-- Every Laurent polynomial over S is a polynomial in T plus a polynomial in T⁻¹ without
constant term: S[T, T⁻¹] = S[T] + T⁻¹ S[T⁻¹], that is, H¹(ℙ¹, 𝒪) = 0. -/
lemma laurent_split : Surjective fun (P, Q) ↦ @toLaurent S _ P + LaurentPolynomial.invert
    (X * Q).toLaurent := (·.induction_on' (fun _ _ ⟨x, a⟩ ⟨y, b⟩ ↦ ⟨x + y, by grind⟩)
    (·.rec (⟨⟨monomial · ·, 0⟩, by simp⟩) (⟨⟨0, monomial · ·⟩, by simp [Int.negSucc_eq]⟩)))

include h

omit [ThePrime p] in
lemma natCast_eq_zero_of_algebra : (p : B) = 0 := by grind [map_natCast (algebraMap S B) p]

lemma PerfectAlg.closed_under_widePushoutShape J : ObjectProperty.IsClosedUnderColimitsOfShape (C :=
  CommAlg S) (PerfectRing · p) (WidePushoutShape J) := pow_one p ▸ ⟨fun _ ⟨c⟩ ↦
  ⟨(ConcreteCategory.isIso_iff_bijective _).1 <| @isIso_app_coconePt_of_preservesColimit _ _ _ _ _ _
  _ _ _ (⟨fun B ↦ CommRingCat.ofHom (frobPow (natCast_eq_zero_of_algebra h B) 1), by
  aesop (add simp commAlgCatEquivUnder)⟩ : (commAlgCatEquivUnder ⟨S⟩).1 ⋙ Under.forget _ ⟶
      (commAlgCatEquivUnder (.of S)).1 ⋙ Under.forget _ )
  (isoOfAppBijective _ (c.2 · |>.1)).isIso_hom _ c.1.3 _ _⟩⟩

/-- The perfection of B/t, for p = 0 in S: a map e from B to a perfect S-algebra with e(t) = 0,
through which every such map factors; e(r) = e(s) implies t ∣ r^{p^n} − s^{p^n} for some n,
and every element has a p^n-th power in the image. -/
lemma exists_perfection_quotient t : ∃ (c : PerfectAlg S) (e : B →ₐ[S] c.1),
  (∀ {d : PerfectAlg S} (φ : B →ₐ[S] d.1), φ t = 0 → ∃ ψ, .comp ψ e = φ) ∧ (∀ r s, e r = e s → ∃ n,
  t ∣ r ^ p ^ n - s ^ p ^ n) ∧ e t = 0 ∧ ∀ y, ∃ n r, e r = y ^ p ^ n := let Q := B ⧸ span {t}; by
  by_cases! Subsingleton Q
  exact ⟨⟨.of S Q, ⟨bijective_of_subsingleton _⟩⟩, mkₐ .., fun φ _ ↦ ⟨liftₐ _ φ
    (by grind [mem_span_singleton']), rfl⟩, by simp [← eq_zero_iff_dvd, nontriviality]⟩
  have (B) [CommRing B] [Algebra S B] [Nontrivial B] :=
    of_eq_zero out (natCast_eq_zero_of_algebra h B)
  algebraize [(PerfectClosure.of Q p).comp (algebraMap S Q)]
  use ⟨.of S (PerfectClosure Q p), inferInstance⟩, ⟨(PerfectClosure.of ..).comp (Ideal.Quotient.mk
    _), by tauto⟩, @fun d φ _ ↦ by nontriviality d.1; exists ⟨PerfectClosure.lift _ p _
    (Ideal.Quotient.lift _ φ (by simp_all [mem_span_singleton'])), φ.2⟩
  simpa [Q, PerfectClosure.of_apply, mk_eq_iff, iterate_frobenius, ← eq_zero_iff_dvd,
    (mkₐ_surjective S _).exists] using (isPRadical Q p).1

lemma perfectRing_tensor [PerfectRing S p] (B D : PerfectAlg S) : PerfectRing (B.1 ⊗[S] D.1) p :=
  (PerfectAlg.closed_under_widePushoutShape h _).1 _ ⟨⟨_, _, (IsPushout.of_is_coproduct
  (B.1.binaryCofanIsColimit _) CommAlgCat.isInitialSelf).isColimit⟩, (·.rec ‹_› (·.rec B.2 D.2))⟩

/-- For S perfect with p = 0 and f, g in a perfect S-algebra B, there are perfect S-algebras B₁,
B₂ under B and B₀ with g ∣ f in B₁, f ∣ g in B₂ and B → B₁ × B₂ → B₀ → 0 exact as S-modules,
the first map injective after tensoring with any perfect S-algebra. -/
lemma exists_perfect_blowup_charts [PerfectRing S p] (B : PerfectAlg S) f g :
  ∃ (B₁ B₂ B₀ : PerfectAlg S) (i₁ : B.1 →ₐ[S] B₁.1)
  (i₂ : _ →ₐ[S] B₂.1) (j : _ →ₗ[S] B₀.1), i₁ g ∣ i₁ f ∧ i₂ f ∣ i₂ g ∧ Surjective j ∧ Exact
  (i₁.prod i₂) j ∧ ∀ D : PerfectAlg S, Injective ((i₁.prod i₂).toLinearMap.rTensor D.1) := by
  obtain ⟨⟨B₁, E₁, l₁, -, t₁, s₁⟩, ⟨B₂, E₂, l₂, -, t₂, s₂⟩, B₀, E₀, -, k₀, t₀, s₀⟩ :=
    exists_perfection_quotient h _ (C f - C g * X), exists_perfection_quotient h _ (C g - C f * X),
    exists_perfection_quotient h _ (C f - C g * X).toLaurent
  simp [laurent_split.exists, dvd_def, AlgHom.ext_iff] at *
  obtain ⟨⟨j₁, v₁⟩, j₂, v₂⟩ := l₁ (E₀.comp ⟨toLaurent, by simp⟩) (by simpa), l₂ (E₀.comp ⟨.comp
    LaurentPolynomial.invert.toRingHom toLaurent, by simp⟩) (by simp [*, ← map_mul])
  have b {c : PerfectAlg S} n := (c.2.pow _ p n).1
  refine ⟨_, _, B₀, E₁.comp CAlgHom, ⟨_, t₁⟩, E₂.comp CAlgHom, ⟨_, t₂⟩,
    .coprod j₁ (-j₂), (have ⟨n, P, Q, _⟩ := s₀ ·
    (((b n).prodMap (b n)).2 (E₁ P, E₂ (Q * X))).elim fun ⟨y, z⟩ _ ↦ ⟨(y, -z), (b n).1
      (by simp_all [add_pow_prime_pow_eq out, natCast_eq_zero_of_algebra h, ← map_pow])⟩), fun (y,
    z) ↦ ⟨fun e ↦ ?_, by aesop⟩, fun D ↦ .of_ker _ fun x hx ↦ (isReduced_of_perfectRing
    (perfectRing_tensor h ..)).1 _ (nilpotent_iff_mem_prime.2 fun J _ ↦ ?_)⟩
  · have ⟨n, P, hP⟩ := s₁ y; have ⟨m, Q, hQ⟩ := s₂ (z ^ p ^ n); simp [add_neg_eq_zero] at *
    have ⟨N, U, V, hr⟩ := k₀ (P.toLaurent ^ p ^ m) _ (.trans (by simp [*, ← v₁]) (v₂ Q))
    exact ((b (n + m + N)).2.exists.1 (eq_C_of_toLaurent_eq ((P ^ p ^ m) ^ p ^ N - (C f - C g *
      X) * U) (Q ^ p ^ N - (C g - C f * X) * V) (by simp; grind [@LaurentPolynomial.T_sub B.1 _ 1 1,
      LaurentPolynomial.T_zero]))).imp
      fun x a ↦ by simpa [*, -a, pow_add, pow_mul, (b _).1.eq_iff] using congr($(a.symm).map E₁ E₂)
  let φ := IsScalarTower.toAlgHom S (type_of% x) J.ResidueField
  obtain ⟨⟨w, e | e⟩, K, η, -, k, -⟩ := ValuationRing.cond (φ (g ⊗ₜ 1)) (φ (f ⊗ₜ 1)),
    exists_perfection_quotient h _ (φ 0) <;> [skip; have l₁ := @l₂] <;> obtain ⟨ψ, e⟩ :=
    l₁ (η.comp (aevalTower (φ.comp includeLeft) w)) (by simp [← e]) <;> simpa [φ, NeZero.ne] using
    k (φ x) 0 (by convert congrArg (productMap (ψ.comp (by apply_rules [AlgHom.fst, AlgHom.snd]))
    (η.comp (φ.comp includeRight))) hx <;> clear hx <;> induction x <;> simp [*, ← map_mul])

end

open TensorProduct WittVector CategoryTheory CommRingCat Ideal Subfunctor Function Pi RingHom
variable {p} [ThePrime p] (b : CommAlg OFlat)

instance : Algebra Ainf b := .compHom _ constantCoeff

instance : IsScalarTower Ainf OFlat b := .of_compHom ..

variable {p : _} [ThePrime p]

/-- For m in the maximal ideal 𝔪 of O^♭ and t ≠ 0 in O^♭, one can write m = s·k with k in 𝔪 and
s in O^♭ such that t divides a power of s. -/
lemma MaxIdealFlat.exists_smul_eq (m : MaxIdealFlat) {t : OFlat} (h : t ≠ 0) : ∃ s k, s • k = m ∧
  ∃ n, t ∣ s ^ n :=
  (OFlat.isAIC.exists_pow_eq 2 m).imp (by aesop (add simp [sq, OFlat.exists_dvd_pow]))

