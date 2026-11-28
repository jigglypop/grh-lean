import Lib.General.Groups.VirtualCharacters

/-! General lemmas of group theory (textbook or folklore).

This file: Central idempotents of group algebras and their tensor products over product groups. -/

open Fint Function MonoidAlgebra Representation

variable {H} [Group H] {e : ℂ[H]} {V} [AddCommGroup V] [Module ℂ V] {ι} [Fintype ι] {G : ι → _}
  [∀ i, Group (G i)] [∀ i, Finite (G i)] {ρ : Representation ℂ (∀ i, G i) V} {x : ∀ i, ℂ[G i]}

lemma IsClassFunction.commute (h : IsClassFunction e.coeff) x :
    Commute x e := ext (by grind [coeff_mul_apply_left, coeff_mul_apply_right, mul_inv_cancel_left])

lemma asAlgebraHom_eq_sum (σ : Representation ℂ H V) {e : ℂ[H]} [Fintype H] :
    σ.asAlgebraHom e = ∑ s, e.coeff s • σ s := Finsupp.sum_fintype _ _ (by simp)

attribute [local simp] Finset.prod_boole Finset.prod_univ_sum Finsupp.single_apply
  Finsupp.sum_fintype coeff_mul_apply_left one_def

/-- e is a central idempotent of the complex group algebra of a group. -/
def IsCentralProj (e : ℂ[H]) := IsIdempotentElem e ∧ IsClassFunction e.coeff

/-- The multiplicative map sending (x_i), x_i in ℂ[G_i], to ⊗x_i in ℂ[∏G_i], whose coefficient
at (s_i) is the product of the coefficients x_i(s_i). -/
@[simps!] noncomputable def piTensorElem : (∀ i, ℂ[G i]) →* ℂ[∀ i, G i] :=
    ⟨⟨fun x ↦ groupAlgElem fun s ↦ ∏ i, (x i).coeff (s i), by aesop⟩, by aesop⟩

namespace IsCentralProj

lemma map (h : IsCentralProj e) σ : IsCentralProj (mapRingHom H σ e) := h.imp (·.map _) (by aesop)
