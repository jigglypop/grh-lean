import Lib.Shimura.Uniformisation.HolomorphicFamily

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Very general point of a holomorphic family by Baire; countable residue fields.
Schematically dense complex points determine functions, morphisms and maps to projective space. -/

open CategoryTheory AlgebraicGeometry IsLocalRing PointFn Algebra Spec Limits Set Over LineBundle
  equalizer
variable {P} [FinComplexSpace P] {U : Set P} {X R} (s :
  X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
include s

omit s
variable {Z ι} {X Y S : Scheme} {ξ : Z → (_ ⟶ X)} {η : Z → (Spec _ ⟶ S)} [Finite ι] {v : Z → ι → ℂ}

namespace IsSeparatingFamily

/-- Let the complex points ξ_z of X be separating (`IsSeparatingFamily`). Two functions regular on
an open U that agree at all ξ_z lying in U agree at every ring-valued point of U. -/
lemma pointFn_ext (hξ : IsSeparatingFamily ξ) {U f g} (hf : IsRegularOn f U) (hg : IsRegularOn g U)
  (h : ∀ z, LandsIn (ξ z) U → f _ (ξ z) = g _ (ξ z)) A t : LandsIn t U → f A t = g A t :=
  by_contra fun _ ↦ have ⟨_, x⟩ := hξ.2.exists_mem_open (X.basicOpen (hf.exists_ofSection.choose -
    hg.exists_ofSection.choose)).2 (by simp [nonempty_iff_ne_empty, hξ.1]; grind)
  by grind [landsIn_iff_mem.2 x, landsIn_basicOpen, ofSection_eq, LandsIn.mono, X.basicOpen_le,
    isUnit_iff_ne_zero]

variable {X G : Over S} {e : ∀ z, mk (η z) ⟶ X} (he : IsSeparatingFamily (e · |>.left)) {p : ∀ z,
  mk (η z) ⟶ G}
include he

