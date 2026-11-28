import Lib.Cohomology.Etale.RelativeChains
import Lib.General.Geometry.OpenSubfunctors

/-! Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Compatible classes with supports glue when lower degrees vanish. -/


open CategoryTheory Subfunctor CartesianMonoidalCategory Fin Comparison LongExactSeq
variable {C} [Category C] {V X : C ⥤ Type 1} (U : Subfunctor V) {A B : Subfunctor V} (h : A ≤ B)

/-- For subfunctors U and W' ⊂ W of V, the map ℤ[W']/ℤ[U ∩ W'] → ℤ[W]/ℤ[U ∩ W]. -/
abbrev relFreeAb.restrict : relFreeAb (U.preimage A.ι) ⟶ relFreeAb (U.preimage B.ι) :=
  map (homOfLe h) (id le_rfl)

attribute [local simp ←] H.map_comp
attribute [local simp] contravariant exists_fin_succ

/-- For subfunctors U ⊂ V and W ⊂ X, the map ℤ[V × X]/ℤ[U × X ∪ V × W] → ℤ[V]/ℤ[U] ⊗ ℤ[X]/ℤ[W]
sending [(x,y)] to [x] ⊗ [y]. -/
def relFreeAb.prod W : relFreeAb (U.preimage (fst _ X) ⊔ preimage W (snd ..)) ⟶ abTensor
  (relFreeAb U) (relFreeAb W) := abCoker.desc
  (freeAb.prod .. ≫ abTensor.map (π U) _ ≫ (abTensor _).map (π W)) (freeAb.hom_ext fun _ x ↦
  show mk .. ⊗ₜ mk .. = 0 by cases x.2 <;> [rw [mk_eq_zero]; nth_rw 2 [mk_eq_zero]] <;> aesop)
