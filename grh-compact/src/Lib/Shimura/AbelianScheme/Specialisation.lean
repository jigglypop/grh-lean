import Lib.General.Geometry.SeparatingPoints

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Geometric points in locally closed sets; homogeneity and dimension of group schemes.
Properties at geometric specialisations; flat maps are injective on stalks. -/

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme Over Limits.pullback Pullback Set
variable {k X} [Field k] [IsAlgClosed k] (s : X ⟶ Spec ⟨k⟩) [l : LocallyOfFiniteType s]

/-- For X locally of finite type over an algebraically closed field k, every non-empty locally
closed subset S of X contains a k-rational point. -/
lemma exists_point_mem {S} (hS : IsLocallyClosed S) (h : S.Nonempty) : ∃ x : 𝟙_ _ ⟶ Over.mk s,
  x.left (default : Spec _) ∈ S := (@nonempty_inter_closedPoints X _ l.jacobsonSpace _ h hS).elim
  fun x ⟨_, h⟩ ↦ ⟨homMk _ (pointOfClosedPoint_comp s x h), by simpa [pointOfClosedPoint]⟩

/-- Let f : X → S be locally of finite type and k algebraically closed. A k-point t of S whose
image lies in the image of f lifts to a k-point y of X with f ∘ y = t. -/
lemma exists_point_over {S} (f : X ⟶ S) [LocallyOfFiniteType f] {t : Spec ⟨k⟩ ⟶ S} (e : t
    (IsLocalRing.closedPoint k) ∈ range f) : ∃ y, y ≫ f = t := (exists_point_mem (snd ..)
  isOpen_univ.isLocallyClosed ⟨((range_snd ..).ge e).choose, ⟨⟩⟩).elim fun x _ ↦
  ⟨_ ≫ _, x.w_assoc t ▸ _ ≫= condition⟩

/-- Let f : A → S be smooth and η_i dense complex points of S. If every complex point of A over
some η_i is one of the points ξ_z, then the ξ_z are dense in A. -/
lemma IsDenseFamily.of_fibres {A S κ Z η} (d : @IsDenseFamily κ S η) f [s : @Smooth A S f] {ξ : Z →
  _} (h : ∀ i y, y ≫ f =
  η i → ∃ z, ξ z = y) : IsDenseFamily ξ := (d.preimage f.isOpenMap).induction (fun x ⟨i, e⟩ ↦
  mem_closure_iff.2 fun U u m ↦ (exists_point_over (Opens.ι ⟨U, u⟩ ≫ f) (by tauto)).elim
  fun y e ↦ (h i (y ≫ Opens.ι _) e).elim fun z e ↦ ⟨_, (y _).2, z, congr($e _)⟩) (by simp)

open RingHom.FaithfullyFlat Flat

instance {Z} s : Flat (fromSpecStalk Z s) := (SpecMap_iff.2 ((isAffineOpen_opensRange
  _).isLocalization_stalk (id ⟨s, Cover.covers ..⟩)).flat).comp ..

lemma stalkMap_injective_of_flat {X Y} q [@Flat X Y q] y : (⇑(q.stalkMap y)).Injective := injective
  (@.of_flat_of_isLocalHom _ _ _ _ (_) _ _ (stalkMap ..) (q.prop _))
