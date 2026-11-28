import Lib.Adelic.QuotientMeasure.Unimodular

/-! Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Unfolding quotient integrals in stages; pushing quotient measures along surjections.
Unfolding a sum over an orbit or block to the stabiliser quotient. Quotient integral vanishes when
averaging eigenvalue differs from modulus, or nontrivial phase. Continuous invariant functions for
cocompact subgroups are integrable; cocompactness of products. -/

open Classical ENNReal Function MeasureTheory MulAction ProbabilityTheory Topology
  MeasureTheory.Measure

variable {G H V} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Γ : Subgroup G} [DiscreteTopology Γ] (Λ : Subgroup H)
  [DiscreteTopology Λ] (μ : Measure G) [IsHaarMeasure μ] (ν : Measure H) [IsHaarMeasure ν]

section

attribute [local simp ←] map_mul mul_assoc

end

variable {Λ G : Type*} {Y} [Group Λ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MulAction Λ Y] [Countable Y] {i : Λ →* G} (hi : (⇑i).Injective) {Γ S : Subgroup G}
  [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
  (hS : S ≤ Γ) (hC : ∀ᵉ (γ) (y ∈ C), γ • y ∈ C ↔ i γ ∈ S) (hD : ∀ y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C)
  {k : Y → G → ℂ} (hm : ∀ y, Measurable (k y)) (hk : ∀ γ y x, k (γ • y) (i γ * x) = k y x)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
/-- For a countable family of a.e. strongly measurable complex functions k_y with ∫ Σ_y |k_y| dν
finite, the integrals ∫ k_y dν are summable with sum ∫ Σ_y k_y dν. -/
lemma hasSum_integral_of_lintegral {ν : Measure G} (h : ∫⁻ x, tsum (‖k · x‖ₑ) ∂ν < ∞) (hm : ∀ y,
    AEStronglyMeasurable (k y) ν := by fun_prop) : HasSum (ν[k ·]) (∫ x, tsum (k · x) ∂ν) := by
  rw [lintegral_tsum (by fun_prop)] at h
  rw [integral_tsum hm h.ne, (Summable.of_enorm (h.trans_le' _).ne).hasSum_iff]
  grw [enorm_integral_le_lintegral_enorm]

section

attribute [local simp] lintegral_map lintegral_prod lintegral_withDensity_eq_lintegral_mul
  subgroup_smul_def mul_smul Set.indicator mul_assoc

end

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] (μ : Measure G) [IsHaarMeasure μ] {Γ : Subgroup G}
  [DiscreteTopology Γ] {F : G → V} (hi : Γ.FixesLeft F) (hF : Continuous F) {H : Subgroup G}

variable {H : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace Λ] {Γ : Subgroup Λ}
