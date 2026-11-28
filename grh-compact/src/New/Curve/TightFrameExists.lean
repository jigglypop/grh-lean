import New.Curve.PeriodDefs

/-! Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).

This file: For each prime p, tight frames of every large length with a vector v such that every
s₁·conj τ(v) is a p-adic unit, s₁ = `Parameters.periodFactor`. -/

open ComplexConjugate Finset Ideal NeZero Polynomial ZMod

variable {P : Parameters} {s} {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

lemma Parameters.coe_trace_eq_sum z : Algebra.trace P.K (P.E s) z = ∑ τ, Φ τ z := P.phi_algebraMap
  s 1 _ ▸ by simp [← phi_mul, trace_eq_sum_automorphisms, reindex_equiv (P.galOfPlace s)]

lemma Parameters.herm_mem_quadInt {y} x (h : finiteImage id x ∈ Ô (P.E s)) (k :
  finiteImage id y ∈ Ô _) : ∑ τ, Φ τ x * conj (Φ τ y) ∈ quadInt P.d :=
  .imp (by simp_all [coe_trace_eq_sum, Algebra.smul_def]) ((differentialIdeal_le_iff
  (K := P.K) (by simpa using mod_cast P.relDifferentGen_ne_zero s)).1
  (relDifferent_spec isPrimitiveRoot_zetaInt).2.1.ge ⟨x * star y, by
  simpa [Submodule.mem_span_singleton, -map_inv₀] using ⟨⟨_, algebraMap_mem_Ô.1 (by
  convert mul_mem (mem_Ô.2 (v_alpha_mul_relDifferentGen · |>.le))
    (mul_mem h (star_mem_Ô k)); simp [finiteImage, WeilData.α]
  grind [Units.mul_inv, star_mul, star_one])⟩, div_eq_of_eq_mul (by simp) rfl⟩, rfl⟩)

omit [PadicPlace p] in
/-- For φ : E → ℂ_p, the component of the idele α at the place induced by φ, read through φ, is
1/φ(P′(ζ)) (P the N₁-th cyclotomic polynomial) if that place divides (1 + √−d)/2, and 1
otherwise. -/
@[local simp] lemma Parameters.adeleExtension_alpha (φ : _ →+* ℂ_[p]) : adeleExtension φ (P.α s).1 =
  ite (P.c₀InE s ∈ (placeOfEmb φ).1)
  (φ (P.relDifferentGen s))⁻¹ 1 := by split <;> simp [α] <;> simp [adeleExtension, *]

variable (P s)

/-- The powers ζ^i, 0 ≤ i < N₁, of the primitive N₁-th root of unity ζ in E, each taken k times,
form a tight frame of length kN₁ in the sense of `IsTightFrame`. -/
lemma Parameters.isTightFrame_zeta_pow k :
  IsTightFrame (fun i : Fin (N₁ P s) ↦ P.ζ s ^ i.1) (fun _ ↦ k) (k * P.N₁ s) :=
  ⟨fun _ ↦ mul_mem inv_α_mem (algebraMap_mem_Ô.2 ((zetaInt ..).2.pow _)), fun σ τ ↦ by
  split <;> simp [*, starRingEnd_apply, ← map_star_complex, -inv_pow, ← mul_pow, ↓← mul_sum,
    ← sum_range, isPrimitiveRoot_zeta.ne_zero out]
  erw [geom_sum_eq fun h ↦ ‹¬_›
    (Function.LeftInverse.injective mk_Φ congr($((isPrimitiveRoot_zeta.powerBasis P.K).algHom_ext
    (eq_of_mul_inv_eq_one h)).1))]; simp [mul_pow, ← map_pow, isPrimitiveRoot_zeta.1]⟩
