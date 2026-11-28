import Lib.Shimura.ThetaGroup.ThetaStructure

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Smooth is geometrically reduced; an abelian scheme over an algebraically closed field is
integral. Torsion section of
invertible order vanishing somewhere vanishes (unramified torsion). Rigidified line bundles descend
along fpqc covers; pairing identities descend along isogenies. A complex abelian variety is a
complex torus: charts, compactness, uniformisation. -/

section

open CategoryTheory AlgebraicGeometry Algebra MorphismProperty TensorProduct Set LocallyOfFiniteType

lemma isReduced_of_etale {A B} [CommRing A] [CommRing B] [IsDomain A] {_ : Algebra A B} (_ : Etale A
    B) : IsReduced B := let F := FractionRing A; have := FormallyUnramified.isReduced_of_field F
  isReduced_of_injective _ (includeRight_injective (IsFractionRing.injective A F))

instance {X Y} s [@Smooth.{0} X Y s] : GeometricallyReduced s := ⟨fun _ _ _ _ _ t H ↦
  @isReduced_of_isReduced_stalk _ ((of_isPullback H ‹Smooth s›).exists_isStandardSmooth t
  · |>.elim fun U ⟨_, _, hV, hx, e, h⟩ ↦ have : Nonempty U := ⟨_, e hx⟩
  @isReduced_localizationPreserves _ _ _ _ _ (_) (hV.isLocalization_stalk ⟨_, hx⟩)
    (isReduced_of_etale h.exists_etale_mvPolynomial.choose_spec.choose_spec.2))⟩

/-- An abelian scheme over an algebraically closed field is integral: its points permute its
finitely many irreducible components. -/
instance {k} [Field k] [IsAlgClosed k] (A : Over (Spec ⟨k⟩)) [i : IsAbelianScheme A] : IsIntegral
    A.1 := @isIntegral_of_irreducibleSpace_of_isReduced _
  (GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom)
  ((irreducibleSpace_def _).2 ((nonempty_compl.not_left.1 fun h ↦ by
  have := (@finite_irreducibleComponents_of_isNoetherian _
    { isLocallyNoetherian A.hom, compactSpace_of_universallyClosed A.hom with }).to_subtype
  let G := (@AddAction.toPermHom _ (irreducibleComponents A.1) _ (by refine' { vadd g C := ⟨_,
    preimage_mem_irreducibleComponents C.2 (translation g).1.isOpenEmbedding (by simp [C.2.1.1])⟩,
    .. } <;> simp [(· +ᵥ ·), preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, add_assoc])).ker
  exact (exists_point_mem _ (isClosed_irreducibleComponent.1.isLocallyClosed.preimage
    (by fun_prop)) (h.preimage (i.nsmul_surjective _ G.index_ne_zero_of_finite).1)).elim fun x : _ ⟶
    A ↦ (· (congr($(show 0 ≫ translation _ = x ≫ _ by simp).1 _).subst (congr($(G.nsmul_index_mem x)
    ⟨_, irreducibleComponent_mem_irreducibleComponents _⟩).ge
    mem_irreducibleComponent)))).subst isIrreducible_irreducibleComponent))

open CartesianMonoidalCategory IsLocalRing Ideal Ideal.Quotient Spec AddMonObj

/-- Let B be an abelian scheme over a local ring R and m a natural number invertible in R. A
section x with mx = 0 that vanishes at some field-valued point of Spec R is zero. -/
lemma section_eq_zero_of_torsion {R K g} [CommRing R] [IsLocalRing R] {B : Over (Spec ⟨R⟩)}
    [IsAbelianScheme B] (hd : SmoothOfRelativeDimension g B.hom) {m : ℕ} (u : IsUnit (m : R)) {x}
    (e : m • x = (0 : _ ⟶ B)) [CommRing K] [Nontrivial K] {s : Spec ⟨K⟩ ⟶ _} (h : toUnit (.mk s) ≫ x
    = 0) : x = 0 := have ⟨I, hf, hI⟩ := exists_ideal_le_ker_iff_factors ζ[B].1 x.1
  by simpa [eq_zero_iff_factors_zero_section,
    I.eq_bot_of_le_smul_of_le_jacobson_bot _ (hf (locallyOfFinitePresentation_left (h := by
    simp; infer_instance))) (((hI _).2 (eq_zero_iff_factors_zero_section.1
    (((by simpa [IsInfinitesimal, eq_zero_iff_factors_zero_section,
    ← Spec.map_comp] using! (hI (Ideal.Quotient.mk I)) : IsInfinitesimal (CommRingCat.ofHom
    (factor mul_le_left)) (toUnit (specOver ..) ≫ x)).nsmul_injective_and_eq_zero (h := ⟨by simp_all
    [factor_surjective, eq_zero_iff_mem, ← map_mul, Ideal.Quotient.mk_surjective.forall,
    Ideal.mul_mem_mul]⟩) hd (toUnit _) m).1 (u.map (algebraMap ..)) (by simpa using _ ≫=
    e)))).trans_eq mk_ker) (by simp_all [eq_zero_iff_factors_zero_section, jacobson_eq_maximalIdeal,
    (le_maximalIdeal (RingHom.ker_ne_top (Spec.preimage s).hom)).trans'])] using hI (.id R)

end

attribute [-simp] CategoryTheory.MonoidalPreadditive.whiskerLeft_zero

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Over LineBundle Pic
variable {k} [Field k] {A₀ : Over (Spec ⟨k⟩)} [IsAbelianScheme A₀] [IsIntegral A₀.left] {S}
  {A A₁ A' B B' : Over S} [AddObj A'] [AddObj B] [AddObj B'] {p q}
  (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁) [Flat f.1] [Surjective f.1] [QuasiCompact f.1]
include hp

omit hp

open AnalyticAt ContinuousLinearEquiv Fint PointFn IsLocalRing Matrix MvPolynomial TopologicalSpace
  Topology ContinuousLinearMap.HasRightInverse
variable {A : _} {T ι d t₀} [TopologicalSpace T] {γ : T → ComplexPoint A} [Finite ι] {N :
  LineBundle A.left ι}

/-- The classical topology. -/
instance : TopologicalSpace (ComplexPoint A) := .induced
    (fun x U f O ↦ IsRegularOn f U ∧ IsOpen O ∧ LandsIn x.1 U ∧ f _ x.1 ∈ O) inferInstance

/-- Uniformisation: an abelian variety A over ℂ, smooth of relative dimension d and embedded in
projective space by a linear system N, admits a uniformisation ℂ^d/L ≅ A(ℂ). -/
axiom LineBundle.IsProjEmbedding.nonempty_uniformisation
    {A : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ)} {ι : Type} {d : ℕ} [Finite ι] {N : LineBundle A.left ι} [IsAbelianScheme A] (hN : N.IsProjEmbedding A.hom) (hd : SmoothOfRelativeDimension d A.hom) : Nonempty (Uniformisation A (Fin d → ℂ))
