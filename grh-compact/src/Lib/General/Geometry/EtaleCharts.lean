import Lib.Cohomology.Etale.RelativeChains
import Lib.General.Geometry.OpenSubfunctors

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Charts with étale coordinates on functors: lifting criterion, shrinking, products,
intersections, atlases. -/

noncomputable section


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Algebra TensorProduct EtaleChart
  CommAlgCat MvPolynomial Ideal IsLocalization.Away KaehlerDifferential Set Functor Fin Quotient
  AlgHom FormallyUnramified
variable {k} [CommRing k] {X Y : CommAlg k ⥤ Type 1} {A B R : CommAlg k} {d n} (x : Fin d → R) (a :
  EtaleChart d X) (b : EtaleChart n Y) (u : Y ⟶ X) [Mono u]

instance [IsSepFunctor X] [IsSepFunctor Y] : IsSepFunctor (X ⊗ Y) := ⟨fun _ _ _ ↦ ⟨_, fun _ _ ↦ by
  erw [Prod.ext_iff, sup_le_iff]; repeat erw [(IsSepFunctor.exists_ideal ..).choose_spec]⟩⟩

/-- The ring homomorphism k[X_i] → R sending X_i to x_i. -/
abbrev polyEval := (aeval (R := k) x).1

/-- The ring of a chart a as an algebra over the polynomial ring k[X_1, …, X_d], with X_i sent
to the i-th coordinate of a. -/
abbrev EtaleChart.polyAlgebra := (polyEval a.coordinate).toAlgebra

attribute [local instance] EtaleChart.polyAlgebra

instance : Smooth k a.R := @.comp k _ _ _ _ _ _ _ _ _ {} a.etale.instSmooth

variable {x} [IsNoetherianRing k]

/-- Infinitesimal criterion: for k Noetherian, R of finite type and finitely many x_i ∈ R,
k[X_i] → R, X_i ↦ x_i, is étale iff each ζ: R → A lifts uniquely along square-zero
extensions B → A of k-algebras once lifts of the ζ(x_i) are prescribed. -/
lemma etale_polyEval_iff [FiniteType k R] : (polyEval x).Etale ↔ ∀ ⦃A B⦄ (π : B ⟶ A),
  IsSquareZero π → ∀ ζ (b : _ → B),
  (∀ i, π (b i) = ζ (x i)) → ∃! s, s ≫ π = ζ ∧ ∀ i, s (x i) = b i := have E := aeval_X x
  ⟨fun v A B π ⟨l, h⟩ ζ b hb ↦ by
  algebraize [polyEval x, polyEval b, polyEval (π ∘ b)]
  have e := FormallySmooth.liftOfSurjective_apply ⟨_, (funext hb ▸ comp_aeval_apply _ ζ.1 :)⟩
    ⟨_, comp_aeval_apply _ _⟩ l ⟨2, h⟩
  exact ⟨ofHom (.restrictScalars ..), ⟨hom_ext (ext e), (by erw [← E ·, AlgHom.commutes, aeval_X])⟩,
    fun t ⟨p, q⟩ ↦ congr(ofHom ⟨$(ext' _ ⟨2, h⟩ ⟨_, (funext q ▸ comp_aeval_apply _ _ :)⟩ _
    (e · ▸ congr($p _))), _⟩)⟩, fun h ↦ let := (polyEval x).toAlgebra
    ⟨.iff_comp_bijective.2 fun _ _ j I i ↦ .of_existsUnique _ fun ζ ↦ by
  algebraize [j.2.comp C]
  exact (h (ofHom (mkₐ ..)) ⟨exists_rep, I.mk_ker ▸ i⟩ (ofHom (.restrictScalars ..)) _
    (E · ▸ (ζ.2 _).symm)).elim fun s ⟨c, _⟩ H ↦ ⟨⟨_, AlgHom.congr_fun (by aesop : s.1.comp (aeval x)
    = algHom ..)⟩, congr(⟨$c.1, _⟩), fun t _ ↦ congr(⟨$(H (ofHom (.restrictScalars ..)) ⟨by
    bound, (E · ▸ t.2 _)⟩).1, _⟩)⟩, .of_finiteType.1 (.of_restrictScalars_finiteType k ..)⟩⟩

/-- For commutative k-algebras A and B, the k-algebra map A → A ⊗_k B, a ↦ a ⊗ 1, as a morphism
in `CommAlg` k. -/
abbrev tensorInl : A ⟶ of k (A ⊗[k] B) := ofHom includeLeft

/-- For commutative k-algebras A and B, the k-algebra map B → A ⊗_k B, b ↦ 1 ⊗ b, as a morphism
in `CommAlg` k. -/
abbrev tensorInr : B ⟶ of k (A ⊗[k] B) := ofHom includeRight

omit [IsNoetherianRing k] in
lemma existsUnique_tensor_desc (φ : A ⟶ R) (ψ : B ⟶ R) : ∃! χ, tensorInl ≫ χ = φ ∧ tensorInr ≫ χ =
  ψ := ⟨ofHom (productMap φ.1 ψ.1), by aesop⟩

omit [IsNoetherianRing k] in
lemma range_pointMap_prod : .range (pointMap (X.map tensorInl a.point, Y.map tensorInr b.point)) =
  a.locus.preimage (fst ..) ⊓ b.locus.preimage (snd ..) :=
  le_antisymm (fun | _, _, ⟨_, rfl⟩ => ⟨a.locus.2 _ ⟨_, rfl⟩, b.locus.2 _ ⟨_, rfl⟩⟩)
  (by rintro _ ⟨⟩ ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩, ⟨⟩⟩; exact (existsUnique_tensor_desc ‹_› ‹_›).imp' .up (by aesop))

/-- For charts a of X and b of Y, the chart of X×Y on the tensor product of their rings, with
coordinates x_i⊗1 and 1⊗y_j. -/
def EtaleChart.prod := mk _ _
  (append (a.coordinate · ⊗ₜ 1) (1 ⊗ₜ b.coordinate ·)) (have := Smooth.comp k a.R (a.R ⊗[k] b.R)
  etale_polyEval_iff.2 fun _ _ π e ζ _ h ↦ by
    simp_all [forall_fin_add]
    obtain ⟨⟨s, _⟩, t, _⟩ := etale_polyEval_iff.1 a.etale π e (tensorInl ≫ ζ) _ h.1,
      etale_polyEval_iff.1 b.etale π e (tensorInr ≫ ζ) _ h.2
    obtain ⟨χ, ⟨⟨⟩, ⟨⟩⟩, _⟩ := existsUnique_tensor_desc s t
    use χ, ⟨(existsUnique_tensor_desc ..).unique ?_ ⟨rfl, rfl⟩, ?_⟩ <;> bound) (fun _ _ _ e ↦
  (existsUnique_tensor_desc ..).unique (by simpa [← (injective ..).eq_iff] using! Prod.mk.inj e)
  ⟨rfl, rfl⟩) (range_pointMap_prod a _ ▸ (a.isOpenSub.preimage _).inf (b.isOpenSub.preimage _))

instance HasAtlas.isChartCovered [h : HasAtlas d X] : IsChartCovered d X :=
  ⟨by choose _ _ _ _ using h.2; tauto⟩

instance IsChartCovered.prod [IsChartCovered d X] [IsChartCovered n Y] :
  IsChartCovered (d + n) (X ⊗ Y) := ⟨fun _ k _ ↦ ⟨.prod .., (range_pointMap_prod ..).ge _
  ⟨(exists_chart _ k _).choose_spec, (exists_chart _ k _).choose_spec⟩⟩⟩

/-- V is locally everything in X, and ℤ[V] lies in every closed class (`IsClosedClass`)
containing ℤ[h_R] for all charts Spec R of X whose étale coordinates are units. -/
def IsCharting (V : Subfunctor X) := IsLocallyEverything (forget₂ ..) V ∧ ∀ P, IsClosedClass P →
  (∀ {d} (b : EtaleChart d X), (∀ j,
  IsUnit (b.coordinate j)) → P (freeAb (reprBy b.R))) → P (freeAb V.toFunctor)

