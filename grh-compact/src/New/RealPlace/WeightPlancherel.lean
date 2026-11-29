import New.RealPlace.FloorKernels

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Three weight integrals and sliced Plancherel bounds on quadrics and Heisenberg
radicals. -/

open ENNReal FI Fintype Level Matrix MeasureTheory Place ProbabilityTheory Set Size U

attribute [-simp] conjTranspose_fromRows_eq_fromCols_conjTranspose

attribute [local simp] AddChar.map_add_eq_mul IsHermUnit.conjTranspose_eq mulVec_neg
  indicator_apply_le' ascConv heisenbergElem_mulVec mul_add mul_assoc star_mulVec_dotProduct

variable {A ι} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] {m j} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F : Level ι T m} (Γ :
  Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k d p}

lemma Gauge.floorMassLe_of_chart {f K} (hi : (unitriGroup (b + 1)).FixesLeft f) (h : ∀ g ∈ F.boxSet,
  ∃ Ψ, ∫⁻ v in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadric b ≤ K ∧ Measurable Ψ ∧ ∀ σ ∈ GT b, f (σ * g) ≤
  Ψ (orbitPoint b σ)) (hf : Measurable f := by fun_prop) : F.FloorMassLe b K f :=
  fun g ↦ have := measurable_mul_const g measurableSet_isNear
  lintegral_indicator this _ ▸ by
    obtain n | ⟨ξ, c, k⟩ := em' (F.IsNear b g)
    simp +contextual [mt (IsNear.of_floorGroup_mul · _ le_self_add) n]
    obtain ⟨φ, l, n, h⟩ := h _ k
    grw [← l, ← (measurePreserving_orbitPoint b).setLIntegral_comp_preimage measurableSet_vecsOfSize
      n, ← lintegral_indicator_le, ← lintegral_floorMeasure_mul_right le_top
      (by simp +contextual [indicator, hi]) ⟨c, ⟨⟩⟩, lintegral_le_of_ae_imp ae_floorMeasure_mem]
    grind [orbitPoint_mem_vecsOfSize, hasMatSize_box, indicator, zero_le]

/-- If δ^(b) satisfies the fibre bound `Gauge.HasFibreBound` at size 7 with constant M, then floor
b has mass at most M·vol(size 11)^{|ι|}: this bounds θ_b{σ : σg near at b+1} for all g. -/
lemma Gauge.floorMassLe_one b {M} (e : Γ.HasFibreBound b (F.floorQuadric b) 7 M) :
  F.FloorMassLe b (M * ℙ (Γ.ofSize 11) ^ card ι) 1 := Γ.floorMassLe_of_chart (by simp) fun _ _ ↦
  ⟨1, by simpa [vecsOfSize, measurable_one, ← mem_univ_pi, volume_pi_pi, -mem_pi] using
  (setLIntegral_orthonormalPart_le e le_rfl measurable_one)⟩

/-- The constant K_l = fl_l · c^{|ι|} · Λ^{4600(ϱ+1)} of floor l, where fl_l = `Level.floorModulus`
at the unit of the level and c is the Plancherel constant of the place. -/
noncomputable abbrev Gauge.floorConst l := F.floorModulus l * P.c ^ card ι * Γ.Λ ^ (4600 * 𝔰.n)

/-- The constant Λ^{10⁶(ϱ+1)³} of a gauge. -/
noncomputable abbrev Gauge.globalConst := Γ.Λ ^ (10 ^ 6 * 𝔰.n ^ 3)

