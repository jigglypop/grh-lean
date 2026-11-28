import Lib.General.Measure.HaarModulus

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Generalised index is invariant under the involution; lattice index is index of the
determinant. -/

variable {A} [CommRing A] {R : Subring A} {n} [Fintype n] {M : Matrix n n A}

lemma IsIntMatrix.det_mem (h : IsIntMatrix R M) : M.det ∈ R :=
  R.subtype.map_det (⟨_, h · ·⟩) ▸ by simp

lemma IsIntMatrix.adjugate (h : IsIntMatrix R M) :
    IsIntMatrix R M.adjugate := R.subtype.map_adjugate (⟨_, h · ·⟩) ▸ by aesop_cat

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A] [H : IsAdelic R] (a : A) {M : GL n A}

lemma one_le_genIndex {u} (h : u ∈ R) (i : IsUnit u) : 1 ≤ genIndex u := by
  simpa [H.exists_topology.elim genIndex_eq_card, *] using! genIndex_pos i.unit

include R

@[simp] lemma genIndex_star : genIndex (star a) = genIndex a := by
  obtain h | ⟨a, rfl⟩ := em' (IsUnit a); simp [genIndex.map_nonunit, h]
  simp [← Units.coe_star, ← genIndex_eq_inv_distribHaarChar,
    H.exists_topology.elim (inv_distribHaarChar_eq_relIndex_div R.toAddSubgroup)]
  congr 2 <;> rw [← AddSubgroup.relIndex_pointwise_smul (@starRingAut A ..)] <;> congr 1 with <;>
    simp [AddSubgroup.pointwise_smul_def] <;> grind [H.1.1, star_star]
