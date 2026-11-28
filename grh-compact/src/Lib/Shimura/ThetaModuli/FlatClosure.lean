import Lib.Shimura.Uniformisation.UniformisationExists

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family) (known
result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Schematic density of points passes to stalks and to fibre products. Coordinates locally
regular combinations of a linear system form a system of same class. Closure of theta points over
the base is flat with reduced fibres. -/

section

open CategoryTheory AlgebraicGeometry Limits pullback Set Scheme Spec Pullback Over PointFn Filter
variable {S} [IsReduced S] {A B : Over S} {V W J} [Finite J] {ξ : J → (_ ⟶ S)}
  {η : W → (Spec ⟨ℂ⟩ ⟶ S)} [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom]

omit [IsReduced S] in
/-- Let A be reduced, z: A → S, s ∈ S, and x_w dense complex points of A with finitely many images
in S. Then A ×_S Spec O_{S,s} is reduced, and the lifts of the x_w to it are dense. -/
lemma isSeparatingFamily_stalk {A z x} [IsReduced A] (d : @IsDenseFamily W A x) (hx : (range (x · ≫
  z)).Finite) s : IsSeparatingFamily fun n : Σ' w ψ, map ψ ≫ S.fromSpecStalk s = x w ≫ z ↦ lift _ _
  n.2.2.symm := ⟨@isReduced_of_isReduced_stalk _ (⟨(fst z _).stalkMap_surjective · |>.forall.2
  (by simp [IsNilpotent.map_iff, stalkMap_injective_of_flat])⟩), (fst z _).isEmbedding.dense_iff.2
  fun y ↦ (((mem_closure_iff_frequently.1 (d _)).and_eventually (z.continuous.tendsto _
  (range_fromSpecStalk.le ((range_fst ..).le ⟨y, rfl⟩) (hx.eventually_all.2 fun p _ ↦
  eventually_imp_distrib_right.2 (specializes_iff_mem_closure (x := p _).2 ·.mem_closure))))).mono
  fun | _, ⟨⟨w, rfl⟩, b⟩ => ⟨_, ⟨⟨w, S.presheaf.stalkSpecializes (b _ ⟨w, rfl⟩ rfl) ≫ _, by
  simpa [-Hom.comp_base] using Spec_stalkClosedPointTo_fromSpecStalk _⟩, rfl⟩, by
  erw [← Hom.comp_apply, lift_fst]⟩).mem_closure⟩

lemma stalk_eq_zero_of_dense (hξ : IsDenseFamily ξ) {x} a (h : ∀ n : Σ' i ψ,
  map ψ ≫ S.fromSpecStalk x = ξ i, n.2.1 a = 0) : a = 0 := by simpa using ((isSeparatingFamily_stalk
  hξ (toFinite _) x).pointFn_ext (f := fun _ y ↦ preimage (y ≫ snd ..) a) (by simp [IsRegularOn])
  (isRegularOn_ofSection 0) (by simpa [lift_snd]) _ (inv (snd (𝟙 _) _)) landsIn_top)

open MonoidalCategory IsSchemeTheoreticallyDominant LocallyOfFiniteType CartesianMonoidalCategory

/-- Let S be reduced, locally noetherian, with a dense finite set of complex points; A, B flat,
locally of finite type, A reduced. If y_w : T_w → B separate B and e_w(v) : T_w → A separate
A ×_S T_w, the (e_w(v), y_w) separate A ×_S B (`IsSeparatingFamily`). -/
lemma IsSeparatingFamily.prod [IsLocallyNoetherian S] [Flat A.hom] [Flat B.hom] {y : ∀ w,
  .mk (η w) ⟶ B} {e : ∀ _, V → (_ ⟶ A)} (k : IsSeparatingFamily (y · |>.1)) (hξ :
  IsDenseFamily ξ) (r : IsReduced A.left) (h : ∀ w, IsSeparatingFamily fun
  v ↦ lift _ (𝟙 _) (e w v).w) : IsSeparatingFamily fun z : W × V ↦ (lift (e _ z.2) (y z.1)).1 := by
  let j := A.hom.smoothLocus.ι
  obtain _ := k.1, isLocallyNoetherian A.hom, isLocallyNoetherian B.hom,
    (j ≫ A.hom).smoothLocus_eq_top_iff.1 (by simp [j, ← j.preimage_smoothLocus_eq]), @of_isDominant
    _ _ j ⟨((dense_iff_closure_eq.2 genericPoints.closure).mono ((fun k ↦ @.of_perfectField _ _
    k.toField (IsLocalHom.isField (stalkMap_injective_of_flat ..) k).toField (_) (@.ofCharZero _ (_)
    (not_forall.1 (one_ne_zero ∘ stalk_eq_zero_of_dense hξ 1)).choose.2.1.1.charZero)
    (stalkMap ..)) ∘ isField_stalk_of_closure_mem_irreducibleComponents _ ·)).denseRange_val⟩ _
  use isReduced ((pullbackRightPullbackFstIso _ _ j).inv ≫ snd ..), (k.2.preimage (Hom.isOpenMap
    _)).induction (fun t ⟨w, a⟩ ↦ (by simpa [range_map, whiskerLeft_left] using ⟨_, a⟩ : t ∈ range
    (A ◁ y w).1).choose_spec ▸ map_mem_closure (by fun_prop) ((h w).2 _) fun _ ⟨q, o⟩ ↦ o ▸
    ⟨⟨w, q⟩, congr($(lift_whiskerLeft (e ..) (𝟙 _) _).1 _).symm⟩) (by simp)

end

open CategoryTheory PointFn LineBundle AlgebraicGeometry Limits MvPolynomial Scheme RingHom Flat
  pullback Over

attribute [local simp] lift_fst lift_snd specMap
