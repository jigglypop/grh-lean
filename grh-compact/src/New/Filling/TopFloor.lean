import New.RealPlace.LocalTheorem
import New.Filling.StandardLevel

/-! Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Finite Bessel function; shell, frequency and bottom-value bounds for its forms. Top
kernel of finite system: local constancy, positivity, packet energy bound, transform. -/

noncomputable section

open Finset Subgroup ENNReal InnerProductSpace Level Matrix MeasureTheory IntegralPlace Place
  QuotientGroup SemilocalField Set Size MeasureTheory.Measure Measure ComplexOrder Function Filter

attribute [local simp] div_eq_top mul_eq_top mul_mem indicator Units.smul_def weylRatio intVectors
  le_of_lt mul_assoc mul_pow genIndex_pos prod_mem

variable {A ι} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P :
  IntegralPlace A] [Fintype ι] {m} {T : 𝔰.Form A}
  [IsHermUnit T.splitGram] {F : Level ι T (m + 1)} {x y u k : T.G} {g : Aˣ} {u' : T.G} {g' : Aˣ}

/-- The function χ_g equal to ψ(σ(u)/g) on uK(g), for a chosen u in 𝖴, and to 0 off 𝖴K(g); σ(u)
sums the entries at the simple roots, 𝖴 = `besselU`, K(g) = `unitaryLevel` R g. -/
def IntegralPlace.phase g z := if h : ∃ u ∈ T.besselU,
  u⁻¹ * z ∈ unitaryLevel R g _ then P.ψ (g⁻¹.1 * simpleRootSum h.choose) else 0

section

omit [IsHermUnit T.splitGram]

lemma IntegralPlace.phase_mul_of_mem_unitaryLevel (hk : k ∈ unitaryLevel R g _) : phase g (y * k) =
  phase g y := by simp [phase, ← mul_assoc, mul_mem_cancel_right hk]

@[fun_prop] lemma IntegralPlace.continuous_phase : Continuous (phase (T := T) g) :=
    (isLocallyConstant_of_eventually_mul (.mono (unitaryLevel_open_compact.1.mem_nhds (one_mem _))
  fun _ k _ ↦ phase_mul_of_mem_unitaryLevel k)).continuous

lemma IntegralPlace.unitaryLevel_le_unitaryLevel_one : unitaryLevel R g T.splitGram ≤
  unitaryLevel R 1 _ := fun _ ↦ (unitaryLevel_one.ge ·.1)

end

/-- The type of subgroups Z of the unitary group with K(g) ≤ Z ≤ K, where K(g) is the principal
congruence subgroup of F and K the integral unitary group. -/
abbrev Level.IntermediateGroup (F : Level ι T (m + 1)) := ↥(Icc F.congGroup (unitaryLevel R 1 _))

/-- The product over the floors l < ϱ of the volumes `Level.floorModulus` l; used as the mass of 𝖴 ∩
K(g) in the unipotent group. -/
abbrev Level.unipotentMass (F : Level ι T (m + 1)) := ∏ l ∈ .range 𝔰.ϱ, F.floorModulus l

/-- The set of cosets K(g)a, a in Z, of the level group K(g) in the group Z containing it. -/
def Level.IntermediateGroup.Cosets (Z : F.IntermediateGroup) :=
  Quotient (rightRel (F.congGroup.subgroupOf Z))

instance (Z : F.IntermediateGroup) : Fintype Z.Cosets := @fintypeQuotientRightRel _ _ _
  (fintypeOfIndexNeZero (unitaryLevel_open_compact.2.relIndex_ne_zero unitaryLevel_open_compact.1 <|
  relIndex_eq_zero_of_le_right Z.2.2 ·))

@[simp] lemma Level.unipotentMass_ne_zero_and_ne_top : F.unipotentMass ≠ 0 ∧
  F.unipotentMass ≠ ∞ := by simp [unipotentMass, floorModulus, prod_eq_zero_iff, prod_ne_top]

variable (Z : F.IntermediateGroup) [h : IsStdLevel F] {j K : ℕ} (r t) {p q : ℕ → Aˣ} {ξ : Aˣ} {Γ :
  Gauge F} (hj : j ≤ 𝔰.ϱ) (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k)

lemma IntegralPlace.inv_md_eq_sqrt_genIndex_sq (u : Aˣ) : (P.md u)⁻¹ =
  .ofReal √(_root_.genIndex u.1) ^ 2 := by simp [md_eq_inv_genIndex, ← ofReal_pow]

namespace IntegralPlace.IsStdLevel

include ht

end IntegralPlace.IsStdLevel

variable {A ι j : _} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : _} {T : 𝔰.Form A} (L :
  Set A) [P : IntegralPlace A] [IsHermUnit T.splitGram] [Fintype ι] {F : Level ι T (m + 1)} (Z :
  F.IntermediateGroup) (p q : _) [Fintype j] (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ) (e)

variable {L R e} [h : P.IsStdLevel F]

namespace IntegralPlace.IsStdLevel

attribute [local simp] mul_assoc
