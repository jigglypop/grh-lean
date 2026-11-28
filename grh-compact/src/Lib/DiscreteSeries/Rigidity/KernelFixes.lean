import Lib.DiscreteSeries.CuspKernel.SchurOrthogonality

/-! Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

This file: Discrete series projector on representations: idempotent, fixes highest vectors,
positivity, kills other K-types. -/

open Matrix MeasureTheory ComplexConjugate Complex Norms.L2Operator ComplexOrder GlModule Submodule
  WithLp HCParam
attribute [-simp] _root_.mul_apply
variable {n} [Fintype n] {ε A X} {l : @HCParam n ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)
attribute [local simp] dsKernel mul_assoc maxCompactU.coe_inv div_eq_inv_mul
  conj_weightMinors integral_smul integral_add ne_of_gt strongIntegral_apply casimir RingHom.map_mul

@[fun_prop] lemma continuous_dsKernel : Continuous l.dsKernel := by fun_prop [dsKernel]

/-- For a parameter l = 2λ of any gap h, the complex conjugate of e_{−λ}(x) equals e_λ(x) for
every x in U(diag ε), where e_λ = deg_λ · conj ψ_λ. -/
lemma conj_dsKernel_neg {h} (hg : l.HasGap h) x : conj ((-l).dsKernel x) =
  l.dsKernel x := by simp [formalDegree]

variable {π f} [Nonempty n] {M Y W} [AddCommGroup M] [Module ℂ M] {B ι v c} {ρ : GlModule n M}
  (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (hf :
  Integrable fun g ↦ f g * ‖g.1.1‖ ^ A) (hv : l.IsKHighest ρ l.lowestKType v) (hc :
  ι (ρ.casimirK 1 v) = ofReal c • ι v) (hl : l.casimirValue ≤ c)
attribute [local fun_prop] IsUnitaryRep.continuous

lemma re_integral_pos [NeZero ν] {f} (i : Integrable f ν) (h : ∀ w, 0 < re (f w)) :
    0 < (integral ν f).re := (integral_re i).subst ((integral_pos_iff_support_of_nonneg (h · |>.le)
  i.re).2 (by simp_all [Function.support, neZero_iff]))

variable [CompleteSpace X]

include hg

/-- For n ≥ 1 and l = 2λ of gap 500n³ + A, the function e_λ = deg_λ·conj(ψ_λ) on U(diag ε) is a
continuous integrable minimal idempotent in the sense of `IsIdempotentKernel`. -/
lemma HCParam.HasLargeGap.isIdempotentKernel_dsKernel : IsIdempotentKernel l.dsKernel :=
  ⟨by fun_prop, by simpa using! hg.integrable_norm_pow_smul_dsKernel 0, by simp [↓dsCoeff_inv], by
  simp, fun x y ↦ by simpa [↓← dsCoeff_inv, mul_left_comm,
  mul_comm] using congr(l.formalDegree * $(dsCoeff_schur_orthogonality hg y⁻¹ x))⟩

/-- For n ≥ 1 and l = 2λ of gap 500n³ + A, some smooth compactly supported α on U(diag ε) has ∫
α(x⁻¹) e_λ(x⁻¹g) dx = e_λ(g) for all g. -/
lemma HCParam.HasLargeGap.exists_bump_conv_dsKernel : ∃ α : Bumps ε, ∀ g, ∫ x,
  α.1.1 x⁻¹ * l.dsKernel (x⁻¹ * g) = l.dsKernel g := (exists_smear_dsCoeffSmooth_eq hg
  l.dsGenerator).imp fun _ e ↦ (by simpa [↓← dsCoeff_inv, mul_left_comm] using congr($e ·⁻¹))

include hu hd

include hv hc hl

