import Lib.GaloisRep.BaseChange.BaseChangeWeight

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Tame levels; matching of unit functions at principal congruence level, keeping unramified
places maximal. -/

open NumberField Matrix Set Valued Module Ideal Subtype


variable {E E' n : Type} [Field E] [CMType E] [Field E'] [NumberField E'] [CMType E'] [Algebra E E']
  [Fintype n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ} [hμ : IsStep (E := E) E' μ] {f : E →+* E}
attribute [local simp] ite_mem adeleMap_idem_placesAbove adeleMap_gal_pow
  Algebra.algebraMap_ofSubring idem_mul_self

variable (E' μ) in
/-- At every place u of E' above w, some element of Gal(E'/E) lies outside the inertia group of
u, and μ∘Nm is trivial on the local units at u. -/
def IsStepUnramifiedAt w := ∀ u : FinPlace E', u.below E = w → (∃ σ, σ ∉ u.1.inertia Gal(E'/E)) ∧
  ∀ x, v x.1 = 1 → μ (locIdele _ (localNorm E u x)) = 1

/-- The ring homomorphism between the integral finite adeles of E and of E' induced by an
embedding f: E → E'. -/
noncomputable def intAdeleMap (f : E →+* E') := (adeleMap f).restrict _ _ fun _ ↦
  (adeleMap_mem_Ohat f).2

@[simp] lemma intAdeleMap_iterate i : ∀ x, (intAdeleMap f)^[i] x =
  (adeleMap f ^ i) x := by induction i <;> tauto

include hσ hμ

