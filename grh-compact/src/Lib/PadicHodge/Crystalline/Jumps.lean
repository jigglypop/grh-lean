import Lib.PadicHodge.Limit.LimitDefs

/-! Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Diagonal Galois action on B tensor T written in matrix coordinates. Crystalline cocycles:
functoriality, coboundaries, cocycle rule, saturation. Hodge–Tate weights under base change, twists,
duals, subobjects, restriction of scalars. -/

noncomputable section

attribute [-simp] smul_assoc

variable {p : ℕ} [ThePrime p] {Γ ι B R T : Type _} [Group Γ] [Fintype ι] [OverGp Γ p] [CommRing B]
  [Algebra ℤ_[p] B] [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B] [CommRing R]
  [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
  (ρ : Representation R Γ T) (e : Module.Basis ι ℤ_[p] T)

/-- The monoid homomorphism sending g in Γ to the matrix over Z_p of ρ(g) in a given finite
Z_p-basis e of T. -/
def repMatrix := (LinearMap.toMatrixAlgEquiv e).toMonoidHom.comp (overZp ρ)

/-- The action of Γ on B⊗T in the coordinates of the Z_p-basis e of T: on B^ι, g applies j(g)
coordinatewise, then the matrix of ρ(g). -/
def coordAction : Representation ℤ_[p] Γ (ι → B) := ⟨⟨fun g ↦
  ((repMatrix ρ e g).map (algebraMap _ B)).mulVecLin ∘ₗ actionRep _ _ toGp g, by aesop⟩, by
  simp [LinearMap.ext_iff, mul_smul, Matrix.mulVec_eq_sum, Finset.smul_sum]⟩

variable {p : ℕ} {Γ R R' T T' : Type _} {c : Γ → T} [ThePrime p] [Group Γ] [CommRing R]
  [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup T] [Module R T] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T'] [OverGp Γ p] {ρ : Representation R Γ T} {σ : Representation R' Γ T'}

lemma crysCocycles.map (h : c ∈ crysCocycles ρ) (f : T →ₗ[ℤ_[p]] _) (e : ∀ g x, f (ρ g x) =
  σ g (f x)) : f ∘ c ∈ crysCocycles σ := h.imp' (f.baseChange _) (by grind
  [tensorAction_periodTensorMap, =_ f.baseChange_tmul, baseChange_eq_periodTensorMap])

/-- If T is free over Z_p, every c in Z_f(T) is a cocycle: c(gh) = c(g) + g·c(h) for all g, h. -/
lemma crysCocycles.apply_mul [Module.Free ℤ_[p] T] : c ∈ crysCocycles ρ → ∀ g h, c (g * h) = c g + ρ
  g (c h) | ⟨_, e⟩, _, _ => Module.Flat.tensorProduct_mk_injective ℤ_[p] _ Bcris (by simp [e,
  TensorProduct.tmul_add, ← tensorAction_tensorAction, ← sub_eq_iff_eq_add', ← map_sub]; simp [↓← e,
  tensorAction])

open LinearEquiv Filter Module Submodule LinearMap Finset Classical hodgeTateMaps Algebra
  RingHomClass Fintype Finite IsAlgebraic Matrix

section

attribute [local simp] _root_.zpow_add Finsupp.single_apply toMatrix_apply funext_iff

variable {p : ℕ} [ThePrime p] {Γ R T T' R' ι κ : Type _} [Group Γ] [CommRing R] [AddCommGroup T]
  [Module R T] [Algebra ℤ_[p] R] [AddCommGroup T'] [OverGp Γ p] {ρ ρ' : Representation R Γ T}
  [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R'] {σ : Representation R' Γ T'}
  {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-- For a φ-semilinear map i: T' → T equivariant near 1, the Q̄_p-linear map f ↦ f∘i between the
spaces `hodgeTateMaps` for u, of T at γ and T' at γ' = γ∘φ. -/
def hodgeTateMaps.pull [RingHomCompTriple φ (toRingHom γ) γ'] (i : _ →ₛₗ[φ] T) (hi : ∀ᶠ g in nearOne
  Γ, ∀ x, i (σ g x) = ρ g (i x)) : hodgeTateMaps ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps σ γ' u :=
  ⟨⟨fun f ↦ ⟨f.1 ∘ₛₗ i, (i · |> f.2 |>.mp (hi.mp (by simp_all)))⟩, by tauto⟩, by tauto⟩

variable [Module.Finite R T]

variable [Algebra.IsAlgebraic ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Free R T]

/-- For R algebraic over Z_p, j with open image, T finite free potentially crystalline, and b:
T' → Hom_R(T,R) bijective with b(gx,gy) = χ(g)^c b(x,y), the jump −u−c of T' at γ has the
multiplicity of the jump u of T. -/
lemma jump_eq_of_pairing [Module R T'] {σ} (h : IsPotCrys ρ) (b : T' ≃ₗ[R] T →ₗ[R] R) c (e :
  ∀ g x y, b (σ g x) (ρ g y) = (χ g ^ c).1 • b x y) : jump σ γ u = jump ρ γ (-u - c) := by
  let v := Free.chooseBasis R T; let w := v.dualBasis.map b.symm; choose P k H J using
    h.exists_isHodgeTateFrame v γ
  simp [Multiset.count_map, sub_eq_iff_eq_add, neg_eq_iff_eq_neg,
    (hasJumps_of_rows w (unitOfInvertible
    P.1ᵀ) (-c + -k) (H.mono fun g H i l ↦ by simpa [↓mulVec_mulVec, ← Matrix.map_mul, e, w, ←
    toMatrix₂_compl₂, Matrix.mul_apply, mul_comm, mulVec_apply_eq_sum, smul_smul, apply_ite]
    using congr((χ g
    ^ k i).1 • ((toMatrix₂ w v (b.1 ∘ₗ σ g)).map γ *ᵥ $(H (Pi.single i 1))) l))).1 _, J.1 _]

/-- For R algebraic over Z_p, j with open image and T finite free over R: if Γ acts on T through
χ^c, the jumps at γ are −c, repeated rank T times. -/
lemma hasJumps_of_cyclotomicGp_zpow c (h : ∀ g x, ρ g x = (χ g ^ c).1 • x) :
  HasJumps ρ γ (.replicate (finrank R T) (-c))
  := have := γ.domain_nontrivial; by simpa using (hasJumps_of_rows (finBasis ..) 1 (-c) (by
    simp_all [LinearMapClass.map_smul_of_tower (S := R), eq_comm, one_apply, apply_ite])).1

variable [IsDomain R] [Fintype κ] {S : ι → _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i,
  Module ℤ_[p] (S i)] [∀ i, IsScalarTower ℤ_[p] R (S i)] [∀ i, Free R (S i)] [∀ i, Module.Finite R
  (S i)] {τ : ∀ i, Representation R Γ (S i)} (h : ∀ i, IsPotCrys (τ i)) (e : Basis κ R' T')
  {δ : ι → R →ₐ[ℤ_[p]] ℂ_[p]} [∀ i, RingHomCompTriple φ (toRingHom (δ i)) γ'] (f : ∀ i, T' →ₛₗ[φ] S
  i) (hf : ∀ i, ∀ᶠ g in nearOne Γ, ∀ x, f i (σ g x) = τ i g (f i x)) (hi : LinearIndependent
  ℂ_[p] fun a (l : Σ i, Fin (finrank R (S i))) ↦ δ l.1 ((finBasis ..).coord l.2 (f _ (e a))))

variable [Module ℤ_[p] T'] [FaithfulSMul ℤ_[p] R] (f : ∀ i, T' →ₗ[ℤ_[p]] S i) (e : Basis κ ℤ_[p] T')

/-- Let R ⊃ Z_p be an algebraic domain, S_i finite free over R, f_i: T' → S_i jointly injective
Z_p-linear, (e_a) a finite Z_p-basis of T'. The vectors v_a = (γ(l-th coordinate of f_i
e_a))_{i,γ,l}, γ: R → C_p over Z_p, are C_p-linearly independent. -/
lemma linearIndependent_emb_coords (hi : ∀ x, (∀ i, f i x = 0) → x = 0) :
  LinearIndependent ℂ_[p] fun a (l : Σ i : ι ×
  (R →ₐ[ℤ_[p]] ℂ_[p]), Fin (finrank R (S i.1))) ↦ l.1.2 ((finBasis ..).coord l.2 (f _ (e a))) := by
  refine linearIndependent_iff'.2 (bot_unique (le_of_hodgeTate_stable le_top 0 _ _ ?_ ?_)) <;> intro
    a h g
  ext; simpa [smul_sum] using congr(g • $h ⟨(_, (MulSemiringAction.toAlgHom _ _ g⁻¹).comp _), _⟩)
  intro n _ _ t
  choose b e' using ((InfiniteGalois.mem_bot_iff_fixed _).2 <| t ·); cases funext e'
  let c a : ℤ_[p] := ⟨_, by simpa using n a⟩
  let γ : R →ₐ[ℤ_[p]] ℂ_[p] := IsAlgClosed.lift; algebraize [γ.1]
  simpa [c] using (congr($(linearIndependent_iff.1 e.linearIndependent c (hi _ fun _ ↦ (finBasis
    ..).forall_coord_eq_zero_iff.1 fun _ ↦ (faithfulSMul_tower_top ℤ_[p] ..).algebraMap_injective _
    _ (by simpa [smul_def'] using! congrFun g ⟨(_, _), _⟩ : γ _ = γ _)) ·).1))

instance : RingHomCompTriple (algebraMap ..) (toRingHom γ) (toRingHom (ofId ℤ_[p] _)) := ⟨by simp⟩

variable [Module.Finite ℤ_[p] R]

instance : Fintype (R →ₐ[ℤ_[p]] ℂ_[p]) := ofFinite _

@[simp] lemma card_algHom_eq_finrank : card (R →ₐ[ℤ_[p]] ℂ_[p]) = finrank ℤ_[p] R :=
  (card_eq_nat_card ▸ card_algHom_le_finrank ..).antisymm (by simpa using
  (linearIndependent_emb_coords (R := R) ![.id] (finBasis _ R) (by simp)).fintype_card_le_finrank)

attribute [-simp] toRingHom_ofId
