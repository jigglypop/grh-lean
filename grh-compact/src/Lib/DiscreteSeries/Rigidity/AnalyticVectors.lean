import Lib.General.LinearAlgebra.ExpSurjective
import Lib.DiscreteSeries.Rigidity.CasimirGrowth

/-! Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth). -/

open Matrix InnerProductSpace Fintype Norms.L2Operator Real Int


variable {n} [Fintype n] {M X H} [AddCommGroup M] [Module ℂ M] {ε} {l : @HCParam n ε} {ρ :
  GlModule n M} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H] {ϖ :
  USign ε →* X →L[ℂ] X} {ι B A} (hp : IsUnitaryRep A ϖ B) (hd : IsDerivedAction ϖ ι ρ)

include hd in lemma IsDerivedAction.isCoeffMap [NormedSpace ℂ H] (φ : X →L[ℂ] H) :
  ρ.IsCoeffMap fun g ↦ (φ ∘L ϖ g).1 ∘ₗ ι := by
  intro _ _ _ t; convert! ((sub_self t ▸ hd ..).comp_sub_const ..).map_clm (φ ∘L _)
  simp [rep_apply_apply, mul_assoc, -map_mul]; rcongr
  simp [← exp_add_of_commute, ← add_smul, commute_iff_eq, smul_comm t]

include hp

/-- For a representation π on X with invariant positive definite hermitian form B as in
`IsUnitaryRep`, there are a complex inner product space H and a linear isomorphism j : X → H
with ⟨jx, jy⟩ = B(x,y). -/
lemma IsUnitaryRep.exists_innerProductSpace : ∃ (H : type_of% X) (_ : NormedAddCommGroup H) (_ :
  InnerProductSpace ℂ H) (j : X ≃ₗ[ℂ] H), (∀ x y, ⟪j x, j y⟫_ℂ = B x y) ∧ ∀ g x, ‖j (ϖ g x)‖ = ‖j
  x‖ := by refine' ⟨X, (Core.mk (.mk ⟨(B ·)⟩ ..) _).toNormedAddCommGroup, .ofCore _, 1, _,
  (congr(√$(hp.2 · · _).re))⟩ <;> simp [inner] <;> grind [IsUnitaryRep, Complex.zero_re]

lemma IsUnitaryRep.form_apply_eq_form_inv_apply g x y : B x (ϖ g y) =
  B (ϖ g⁻¹ x) y := by simp [← hp.2 g⁻¹ x, rep_apply_apply]

include hd

lemma IsDerivedAction.form_E_eq_sign_mul a b v w : B (ι (ρ.E a b v)) (ι w) =
  (ε a * ε b).1 * B (ι v) (ι (ρ.E b a w)) := have k Y := ((hd Y v).map_clm (B _)).star.unique (by
    convert (hd (-Y) w).map_clm (B (ι v)); simp [hp.form_apply_eq_form_inv_apply,
      hp.3]; rcongr; simp [← Matrix.exp_neg])
  have m z := k ⟨(z * ε b : ℂ) • single a b 1 - (star z * ε a) • single b a 1,
    ext (by simp [signMatrix]; grind)⟩; by rcases m (ε b), m (.I * ε b); simp_all
    [hp.3, -smul_single, mul_assoc, ← cast_mul]; grind [Complex.I_sq]
