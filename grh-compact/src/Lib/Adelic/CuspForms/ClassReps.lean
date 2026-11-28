import Lib.GLn.SchurModule.WeightRepBasic
import Lib.Adelic.Landherr.WeakApprox

/-! Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: p-adic gauge on algebraic forms: invariance, ultrametric, integral module, weak
approximation. Norm bounded by dual functionals; triangle inequality for finite sums. Class sets,
p-integral representatives, integrality of forms supported on one class. -/

open NormedField Space IsUltrametricDist Matrix Function PolyRep
variable {E n} [Field E] [CMType E] [Fintype n] {κ e p} [Fact p.Prime] (g d : Gf E n)
  (σ : E →+* ℂ_[p]) {k}


variable [ι : PadicPlace p] {ξ} (c γ) (φ : AlgForm (E := E) n κ e) {α s C} {f : α → _}

lemma weylGauge_smul : weylGauge κ e g (c • ξ) = ‖ιₚ c‖ * weylGauge κ e g ξ := by
  simp [weylGauge, ← norm_smul, ← mulVec_smul, comp_def]; rfl

/-- The bound c for the form φ read at d: the gauge of φ(g) at gd and ι is at most c for every
g. -/
def GaugeLe := ∀ g, weylGauge κ e (g * d) (φ.1 g) ≤ c

/-- The valuation ring O_ι ⊂ ℂ of complex numbers whose image under ι : ℂ → ℂ_p has absolute
value at most 1. -/
noncomputable abbrev embValRing := (valuation.comap ιₚ).valuationSubring

/-- The O_ι-module of forms φ in S that are integral at d: the value φ(g) has gauge at most 1 at
gd for every g. -/
noncomputable def integralFormsAt (S : Submodule ℂ (AlgForm n κ e)) d := S.restrictScalars
  embValRing ⊓ by use! .ofPred (GaugeLe d 1), ?_, ?_, fun a ↦ (weylGauge_smul .. |>.trans_le <|
  mul_le_one₀ a.2 ?_ <| · ·) <;> simp_all [GaugeLe, weylGauge, (norm_add_le_max ..).trans]

lemma Kf_le_localLevel {S} : Kf E n ≤ localLevel n S := fun _ h w _ ↦ mem_Kf_iff.1 h w

variable {T} {n : _} [Fintype T] [Fintype n] {κ : T → _} (σ : ℂ ≃+* ℂ)

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  {K : Subgroup (Gf E n)}

/-- The set of classes of I_n at level K: double cosets of the finite adelic unitary group by
its rational points on the left and K on the right. -/
abbrev StdClasses (K : Subgroup (Gf E n)) := DoubleCosets (stdSpace ..).Γf K

variable [HasFiniteType stdRatPoints K] {κ e : _} {χ : K →* ℂ} [Fact (χ =ᶠ[nhds 1] 1)]

noncomputable instance : Fintype (StdClasses K) := @.ofFinite _ HasFiniteType.finite_classes
