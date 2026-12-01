import Gear.CyclicCalculus
import Gear.GramSchur
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Gear Theta Calculus: Cyclic Orbit, Seesaw Integral, and Reproducing-Kernel Engine

Provides the reusable analytic, cyclic-differentiation, orbit-sum, bilinear-integral, and
reproducing-kernel theorems that directly replace the core integral, cyclic-orbit, trace,
and Fock-decay engines inside the live `Main.riemannHypothesis` / `New.grh` proof tree:

1. **Cyclic 4-orbit & Quaternion 4-square Gauss-sum calculus**:
   - `gear_orbit4_sign_eq_one` (4-tooth cyclic gear orbit sign fixing mod 4)
   - `quatMatrix`, `quatMatrix_transpose_mul_self`, `quatAct`,
     `gear_quat4_gaussSum_pow_four_real`
     (Lagrange 4-square quaternion bijection for real fourth powers of Gauss sums)
2. **Cyclic partition-of-unity trace formula**:
   - `gear_partition_finite_and_trace` (finite dimensionality + cyclic trace decomposition)
3. **Cocycle triple-identity algebra, radical subgroup & contractive kernel integrals**:
   - `gear_cocycle_mul_of_triple`, `gear_cocycleRadical`,
     `gear_continuous_smul_lipschitz_op`, `gear_kernelIntegral`
4. **Bilinear kernel integral lift & global Fubini seesaw adjointness**:
   - `gearBilinLift`, `gearBilinLift_exists_clm`, `gearBilinLift_seesaw_adjoint`
5. **Cyclic-shift halving decay, ENNReal Cauchy–Schwarz, Euler cyclic derivative induction,
   and unit-circle mean**:
   - `gear_halving_bound`, `gear_sq_lintegral_le`, `gear_euler_harmonic_induction`,
     `gear_integral_eq_of_circle_mean`, `gear_integral_toCircle`
6. **Holomorphic Gaussian reproducing integral, weighted Gaussian decay & rescaled L² decay**:
   - `gear_differentiable_exp_inner_integral`, `gear_pow_mul_gaussian_le`,
     `gear_gaussian_rescaled_decay_integral`

Lightweight targeted Mathlib imports only; zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.ThetaCalculus

open scoped BigOperators ComplexConjugate Matrix
open Complex Finset MeasureTheory ENNReal

/-! ## 1. Cyclic 4-Orbit Gauss-Sum Sign & Quaternion 4-Square Calculus -/

section OrbitGauss

/-- **4-tooth cyclic gear orbit sign law**: on a finite 2-torsion-free abelian group `X` with
an order-4 rotation `f` (`f (f x) = -x`), an `f`-invariant root-of-unity function `F` with
`F 0 = 1` and real total sum forces any unit-modulus factor `c` satisfying
`c * r ^ a = (∑ F) * r ^ b` (with `r ≡ 1 [ZMOD 4]`) to equal `1`. -/
theorem gear_orbit4_sign_eq_one {X : Type*} [AddCommGroup X] [Fintype X]
    (f : X → X) (F : X → ℂ) (r : ℤ) {a b : ℕ} {c : ℂ}
    (hr : r ≡ 1 [ZMOD 4]) (h₀ : F 0 = 1)
    (h : ∀ x, IsOfFinOrder (F x) ∧ F (f x) = F x ∧ f (f x) = -x ∧ (-x = x ↔ x = 0))
    (hc : ‖c‖ = 1) (re : IsSelfAdjoint (Finset.univ.sum F))
    (e : c * (r : ℂ) ^ a = Finset.univ.sum F * (r : ℂ) ^ b) : c = 1 := by
  classical
  by_contra hc1
  let s : X → Finset X := fun x => {x, f x, -x, -f x}
  have E : r ^ b • ((Finset.univ.erase 0).sum F / 4) = (((r ^ a + r ^ b : ℤ) / -4 : ℚ) : ℂ) := by
    have hs := congr(star $e)
    simp_all [IsSelfAdjoint, ↓star_mul', ← c.inv_eq_conj]
    grind [norm_zero]
  have hint : IsIntegral ℤ ((Finset.univ.erase 0).sum F / 4) := by
    rw [Finset.sum_div, ← Finset.sum_fiberwise_of_maps_to fun _ _ => Finset.mem_image_of_mem s ‹_›]
    refine IsIntegral.sum _ (Finset.forall_mem_image.2 fun y hy => ?_)
    convert IsPrimitiveRoot.isIntegral (.orderOf _) (h y).1.orderOf_pos
    rw [(_ : Finset.filter (fun x => s x = s y) (Finset.univ.erase 0) = s y), Finset.sum_insert] <;>
      grind (splits := 20)
  obtain ⟨k, hk⟩ := (IsIntegral.smul (r ^ b) hint).mem_range_ratCast_iff.1 ⟨_, E.symm⟩
  simp_all [field]
  norm_cast at *
  grind [(hr.pow · |>.eq)]

/-- The `4 × 4` Hurwitz/quaternion integer matrix associated to a 4-tuple `(a, b, c, d)`. -/
def quatMatrix (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a]

/-- Orthogonality of the quaternion matrix: `Mᵀ * M = (a² + b² + c² + d²) • I₄`. -/
theorem quatMatrix_transpose_mul_self (a b c d : ℤ) :
    (quatMatrix a b c d)ᵀ * quatMatrix a b c d =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Right orthogonality of the quaternion matrix: `M * Mᵀ = (a² + b² + c² + d²) • I₄`. -/
theorem quatMatrix_mul_transpose (a b c d : ℤ) :
    quatMatrix a b c d * (quatMatrix a b c d)ᵀ =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Action of a `4 × 4` integer matrix on a 4-tuple in any additive commutative group `G`. -/
def quatAct {G : Type*} [AddCommGroup G] (M : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 4 → G) :
    Fin 4 → G :=
  fun i => ∑ j : Fin 4, M i j • p j

theorem quatAct_mul {G : Type*} [AddCommGroup G]
    (M N : Matrix (Fin 4) (Fin 4) ℤ) (p : Fin 4 → G) :
    quatAct M (quatAct N p) = quatAct (M * N) p := by
  ext i
  simp only [quatAct, Matrix.mul_apply, smul_sum, sum_smul, mul_smul]
  rw [Finset.sum_comm]

theorem quatAct_smul_one {G : Type*} [AddCommGroup G] (k : ℤ) (p : Fin 4 → G) :
    quatAct (k • (1 : Matrix (Fin 4) (Fin 4) ℤ)) p = fun j => k • p j := by
  ext j
  simp [quatAct, Matrix.one_apply]

theorem map_quatAct {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    (π : A →+ G) (M : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 4 → A) (i : Fin 4) :
    π (quatAct M x i) = quatAct M (fun j => π (x j)) i := by
  simp [quatAct, map_sum, map_zsmul]

/-- **Quaternion 4-square Gauss-sum reality law**: for any finite abelian group `G`, surjective
homomorphism `π : A →+ G`, and bi-additive form `Φ : A →+ A →+ ℂ`, if `q (π x) = exp (Φ x x)`
for all `x : A`, then `(∑ z : G, conj (q z)) ^ 4 = (∑ z : G, q z) ^ 4`. -/
theorem gear_quat4_gaussSum_pow_four_real {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    [Fintype G] (π : A →+ G) (hπ : Function.Surjective π) (Φ : A →+ A →+ ℂ)
    (q : G → ℂ) (H : ∀ x : A, q (π x) = Complex.exp (Φ x x)) :
    (∑ z : G, conj (q z)) ^ 4 = (∑ z : G, q z) ^ 4 := by
  have : Nonempty G := ⟨0⟩
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hcard_sq_ge : 1 ≤ Fintype.card G ^ 2 := by nlinarith
  obtain ⟨a, b, c, d, he⟩ := (Fintype.card G ^ 2 - 1).sum_four_squares
  let M : Matrix (Fin 4) (Fin 4) ℤ := quatMatrix a b c d
  have hT : ∀ z : G, (1 : ℂ) = q z ^ Fintype.card G ^ 2 := by
    intro z
    obtain ⟨x, rfl⟩ := hπ z
    have h0 : π (Fintype.card G • x) = 0 := by
      rw [map_nsmul, card_nsmul_eq_zero]
    have hq0 : q 0 = 1 := by
      have := H 0
      simpa using this
    have h1 := H (Fintype.card G • x)
    have h2 : Φ (Fintype.card G • x) (Fintype.card G • x) =
        ((Fintype.card G ^ 2 : ℕ) : ℂ) * Φ x x := by
      simp [map_nsmul, nsmul_eq_mul, sq, mul_assoc]
    rw [h0, hq0, h2, Complex.exp_nat_mul, ← H x] at h1
    exact h1
  have hconj : ∀ z : G, conj (q z) = q z ^ (Fintype.card G ^ 2 - 1) := by
    intro z
    have hnorm : ‖q z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hT z).symm (by positivity)
    rw [← Complex.inv_eq_conj hnorm]
    exact inv_eq_of_mul_eq_one_left (by
      rw [← pow_succ, Nat.sub_add_cancel hcard_sq_ge]
      exact (hT z).symm)
  simp_rw [hconj, Fintype.sum_pow]
  have hM_mul : M * (-Mᵀ) =
      -(((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2) •
        (1 : Matrix (Fin 4) (Fin 4) ℤ)) := by
    rw [Matrix.mul_neg, quatMatrix_mul_transpose]
  have hez : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = ((Fintype.card G ^ 2 : ℕ) : ℤ) - 1 := by
    have h1 : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = ((Fintype.card G ^ 2 - 1 : ℕ) : ℤ) :=
      congrArg Nat.cast he
    rw [Nat.cast_sub hcard_sq_ge] at h1
    push_cast at h1 ⊢
    exact h1
  refine Finset.sum_bijective (quatAct M)
    (Finite.surjective_iff_bijective.1 fun p => ⟨quatAct (-Mᵀ) p, ?_⟩) (by simp) ?_
  · rw [quatAct_mul, hM_mul, hez, ← neg_smul, quatAct_smul_one]
    ext j
    have hcard_z : ((Fintype.card G ^ 2 : ℕ) : ℤ) • p j = 0 := by
      rw [natCast_zsmul, pow_two, mul_nsmul, card_nsmul_eq_zero]
    rw [neg_sub, sub_smul, one_smul, hcard_z, sub_zero]
  · intro p _
    have hp : ∀ i, ∃ x : A, π x = p i := fun i => hπ (p i)
    choose x hx using hp
    have hpi_vec : ∀ i, π (quatAct M x i) = quatAct M p i := by
      intro i
      rw [map_quatAct]
      simp [hx]
    have hsum : ∑ i : Fin 4, Φ (quatAct M x i) (quatAct M x i) =
        ((Fintype.card G ^ 2 - 1 : ℕ) : ℂ) * ∑ i : Fin 4, Φ (x i) (x i) := by
      have hec : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 + (d : ℂ) ^ 2) =
          ((Fintype.card G ^ 2 - 1 : ℕ) : ℂ) := by
        exact_mod_cast he
      rw [← hec]
      simp [M, quatAct, quatMatrix, Fin.sum_univ_four, map_add, map_zsmul, zsmul_eq_mul]
      ring
    calc
      ∏ i : Fin 4, q (p i) ^ (Fintype.card G ^ 2 - 1)
          = ∏ i : Fin 4, Complex.exp (Φ (x i) (x i)) ^ (Fintype.card G ^ 2 - 1) := by
            simp [← hx, H]
      _ = Complex.exp (((Fintype.card G ^ 2 - 1 : ℕ) : ℂ) * ∑ i : Fin 4, Φ (x i) (x i)) := by
            rw [Finset.prod_pow, ← Complex.exp_sum, ← Complex.exp_nat_mul]
      _ = Complex.exp (∑ i : Fin 4, Φ (quatAct M x i) (quatAct M x i)) := by rw [hsum]
      _ = ∏ i : Fin 4, q (quatAct M p i) := by
            rw [Complex.exp_sum]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← hpi_vec i, H]

end OrbitGauss

/-! ## 2. Cyclic Partition-of-Unity Trace Formula -/

section CyclicTrace

/-- **Cyclic partition-of-unity trace law**: if a finite family of maps `J i : W →ₗ[A] M` and
`P i : M →ₗ[A] W` with weights `w i : A` resolves the identity `∑ i, w i • (J i ∘ₗ P i) = 1`
on `M`, and `W` is finite-dimensional over the field `A`, then `M` is finite-dimensional and
every endomorphism `T : M →ₗ[A] M` has cyclic trace decomposition
`trace A M T = ∑ i, w i * trace A W (P i ∘ₗ T ∘ₗ J i)`. -/
theorem gear_partition_finite_and_trace {A W M I : Type*} [Field A]
    [AddCommGroup W] [Module A W] [Module.Finite A W]
    [AddCommGroup M] [Module A M] [Fintype I]
    (w : I → A) (J : I → W →ₗ[A] M) (P : I → M →ₗ[A] W)
    (hJ : ∑ i : I, w i • (J i ∘ₗ P i) = 1) (T : M →ₗ[A] M) :
    Module.Finite A M ∧
      LinearMap.trace A M T = ∑ i : I, w i * LinearMap.trace A W (P i ∘ₗ T ∘ₗ J i) := by
  classical
  have hfin : Module.Finite A M :=
    Module.Finite.of_surjective (LinearMap.lsum A (fun _ : I => W) A J) fun m =>
      ⟨fun i => w i • P i m, by
        have hm := LinearMap.congr_fun hJ m
        simpa [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_smul] using hm⟩
  refine ⟨hfin, ?_⟩
  have hT : T = ∑ i : I, w i • (T ∘ₗ (J i ∘ₗ P i)) := by
    calc
      T = T * (1 : M →ₗ[A] M) := (mul_one T).symm
      _ = T * ∑ i : I, w i • (J i ∘ₗ P i) := by rw [hJ]
      _ = ∑ i : I, w i • (T ∘ₗ (J i ∘ₗ P i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_smul_comm]
            rfl
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  simpa [LinearMap.comp_assoc] using (LinearMap.trace_comp_cycle T (P i) (J i)).symm

end CyclicTrace

/-! ## 3. Cocycle Triple-Identity Algebra, Radical Subgroup & Kernel Integrals -/

section CocycleAlgebra

/-- **Cocycle triple-identity multiplication law**: if `ω : G → R` satisfies `ω 1 = 1` and
`ω (g * h)⁻¹ * ω g * ω h = c g h • 1` with `c g 1 = 1` for all `g`, then
`ω g * ω h = c g h • ω (g * h)`. -/
theorem gear_cocycle_mul_of_triple {G R k : Type*} [Group G] [Monoid R] [Monoid k]
    [MulAction k R] [IsScalarTower k R R] [SMulCommClass k R R]
    (ω : G → R) (c : G → G → k)
    (h1 : ω 1 = 1) (hc1 : ∀ g, c g 1 = 1)
    (htriple : ∀ g h, ω (g * h)⁻¹ * ω g * ω h = c g h • 1)
    (g h : G) : ω g * ω h = c g h • ω (g * h) := by
  have hinv_left : ∀ x, ω x⁻¹ * ω x = 1 := fun x => by
    have := htriple x 1
    simpa [h1, hc1 x] using this
  have hinv_right : ∀ x, ω x * ω x⁻¹ = 1 := fun x => by
    simpa [inv_inv] using hinv_left x⁻¹
  calc
    ω g * ω h = (ω (g * h) * ω (g * h)⁻¹) * (ω g * ω h) := by rw [hinv_right, one_mul]
    _ = ω (g * h) * (ω (g * h)⁻¹ * ω g * ω h) := by simp [mul_assoc]
    _ = ω (g * h) * (c g h • 1) := by rw [htriple g h]
    _ = c g h • ω (g * h) := by rw [mul_smul_comm, mul_one]

/-- **Cocycle radical subgroup**: for any 2-cocycle `c : G → G → k` satisfying `c g 1 = 1` and
`c g h * c (g * h) s = c h s * c g (h * s)`, the elements `{s | ∀ g, c g s = 1}` form a
`Subgroup G`. -/
def gear_cocycleRadical {G k : Type*} [Group G] [Monoid k]
    (c : G → G → k) (hc1 : ∀ g, c g 1 = 1)
    (hcoc : ∀ g h s, c g h * c (g * h) s = c h s * c g (h * s)) : Subgroup G where
  carrier := {s | ∀ g, c g s = 1}
  one_mem' := hc1
  mul_mem' {s t} hs ht g := by
    have h := hcoc g s t
    rw [hs g, ht (g * s), ht s, one_mul, one_mul] at h
    exact h.symm
  inv_mem' {s} hs g := by
    have h := hcoc g s⁻¹ s
    rw [hs (g * s⁻¹), hs s⁻¹, inv_mul_cancel, hc1 g, mul_one, one_mul] at h
    exact h

/-- **Joint continuity for scalar-twisted Lipschitz operator families**: if `Δ : G → ℂ` is
continuous, `T : G → E →L[ℂ] F` has uniform operator norm bound `‖T g‖ ≤ C`, and `g ↦ T g v`
is continuous for every `v`, then `(g, v) ↦ Δ g • T g v` is jointly continuous. -/
theorem gear_continuous_smul_lipschitz_op {G E F : Type*}
    [TopologicalSpace G]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (Δ : G → ℂ) (T : G → E →L[ℂ] F) (C : NNReal)
    (hΔ : Continuous Δ) (hC : ∀ g, ‖T g‖ ≤ C) (hTv : ∀ v, Continuous fun g => T g v) :
    Continuous fun p : G × E => Δ p.1 • T p.1 p.2 :=
  hΔ.fst'.smul
    (continuous_prod_of_continuous_lipschitzWith' (fun p : G × E => T p.1 p.2) C
      (fun g => (T g).lipschitzWith.weaken (hC g)) hTv)

/-- **Contractive reproducing kernel integral**: given an isometric ring endomorphism
`σ : ℂ →+* ℂ`, a normed space `M` equipped with a continuous, integrable `L¹`-isometric
evaluation `eval : M →ₗ[ℂ] (W → ℂ)`, and a strongly continuous contractive kernel
`K : W → X →L[ℂ] Y`, builds the contractive `σ`-semilinear operator `M →SL[σ] X →L[ℂ] Y`
sending `v ↦ (x ↦ ∫ y, σ (eval v y) • K y x ∂μ)`. -/
def gear_kernelIntegral {W M X Y : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {μ : Measure W}
    [SeminormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [SecondCountableTopologyEither W Y]
    (σ : ℂ →+* ℂ) [RingHomIsometric σ]
    (eval : M →ₗ[ℂ] (W → ℂ))
    (heval_cont : ∀ v : M, Continuous (eval v))
    (heval_int : ∀ v : M, Integrable (eval v) μ)
    (heval_norm : ∀ v : M, ‖v‖ = ∫ y, ‖eval v y‖ ∂μ)
    (K : W → X →L[ℂ] Y) (hK : ∀ x, Continuous (K · x)) (hC : ∀ y x, ‖K y x‖ ≤ ‖x‖) :
    M →SL[σ] X →L[ℂ] Y := by
  have hi : ∀ (v : M) (x : X), Integrable (fun y => σ (eval v y) • K y x) μ := fun v x =>
    ((heval_int v).smul_const x).mono
      ((σ.isometry.continuous.comp (heval_cont v)).fun_smul (hK x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        simp only [norm_smul, RingHomIsometric.norm_map]
        exact mul_le_mul_of_nonneg_left (hC y x) (norm_nonneg _))
  refine LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ σ (RingHom.id ℂ)
      (fun v x => ∫ y, σ (eval v y) • K y x ∂μ)
      (fun v₁ v₂ x => by
        simp only [map_add, Pi.add_apply, add_smul]
        exact MeasureTheory.integral_add (hi v₁ x) (hi v₂ x))
      (fun c v x => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]
        exact MeasureTheory.integral_smul (σ c) _)
      (fun v x₁ x₂ => by
        simp only [map_add, smul_add]
        exact MeasureTheory.integral_add (hi v x₁) (hi v x₂))
      (fun c v x => by
        simp only [map_smul, RingHom.id_apply, smul_comm (σ _) c]
        exact MeasureTheory.integral_smul c _))
    1 fun v x => by
      simp only [LinearMap.mk₂'ₛₗ_apply, one_mul]
      calc
        ‖∫ y, σ (eval v y) • K y x ∂μ‖
            ≤ ∫ y, ‖eval v y‖ * ‖x‖ ∂μ :=
          MeasureTheory.norm_integral_le_of_norm_le ((heval_int v).norm.mul_const ‖x‖)
            (Filter.Eventually.of_forall fun y => by
              simp only [norm_smul, RingHomIsometric.norm_map]
              exact mul_le_mul_of_nonneg_left (hC y x) (norm_nonneg _))
        _ = (∫ y, ‖eval v y‖ ∂μ) * ‖x‖ := MeasureTheory.integral_mul_const _ _
        _ = ‖v‖ * ‖x‖ := by rw [heval_norm v]

end CocycleAlgebra

/-! ## 4. Bilinear Kernel Integral Lift & Global Seesaw Fubini Adjointness -/

section BilinearLift

/-- **Bilinear kernel integral lift**: given a kernel `K : X → G → H → ℂ` linear in `φ : X`,
a measure `μ` on `G`, and a submodule `S` of functions on `G` such that `g ↦ K φ g h * y g` is
`μ`-integrable for every `φ, y ∈ S, h`, produces the `ℂ`-bilinear integral lift
`X →ₗ[ℂ] S →ₗ[ℂ] H → ℂ`. -/
def gearBilinLift {X G H : Type*} [AddCommGroup X] [Module ℂ X]
    [MeasurableSpace G] (μ : Measure G) (S : Submodule ℂ (G → ℂ))
    (K : X → G → H → ℂ)
    (hK_add : ∀ φ₁ φ₂ g h, K (φ₁ + φ₂) g h = K φ₁ g h + K φ₂ g h)
    (hK_smul : ∀ (c : ℂ) φ g h, K (c • φ) g h = c * K φ g h)
    (hint : ∀ (φ : X) (y : S) (h : H), Integrable (fun g => K φ g h * y.1 g) μ) :
    X →ₗ[ℂ] S →ₗ[ℂ] H → ℂ :=
  LinearMap.mk₂ ℂ (fun φ y h => ∫ g, K φ g h * y.1 g ∂μ)
    (fun φ₁ φ₂ y => by
      ext h
      simp only [Pi.add_apply, hK_add, add_mul]
      exact MeasureTheory.integral_add (hint φ₁ y h) (hint φ₂ y h))
    (fun c φ y => by
      ext h
      simp only [Pi.smul_apply, smul_eq_mul, hK_smul, mul_assoc]
      exact MeasureTheory.integral_const_mul c _)
    (fun φ y₁ y₂ => by
      ext h
      simp only [Pi.add_apply, Submodule.coe_add, mul_add]
      exact MeasureTheory.integral_add (hint φ y₁ h) (hint φ y₂ h))
    (fun c φ y => by
      ext h
      simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul, mul_left_comm]
      exact MeasureTheory.integral_const_mul c _)

/-- **Continuous linear functional lift without `strongIntegral`**: on a finite measure space
`(G, μ)`, if `K : X → G → H → ℂ` is `ℂ`-linear in `φ`, `g ↦ K φ g h * y g` is integrable,
and `‖K φ g h * y g‖ ≤ M h * ‖φ‖` uniformly in `g`, then each `h ↦ (φ ↦ ∫ g, K φ g h * y g ∂μ)`
is a continuous linear functional `X →L[ℂ] ℂ`. -/
theorem gearBilinLift_exists_clm {X G H : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (K : X → G → H → ℂ) (y : G → ℂ) (M : H → ℝ)
    (hK_add : ∀ φ₁ φ₂ g h, K (φ₁ + φ₂) g h = K φ₁ g h + K φ₂ g h)
    (hK_smul : ∀ (c : ℂ) φ g h, K (c • φ) g h = c * K φ g h)
    (hint : ∀ φ h, Integrable (fun g => K φ g h * y g) μ)
    (hbound : ∀ φ g h, ‖K φ g h * y g‖ ≤ M h * ‖φ‖) :
    ∃ L : H → X →L[ℂ] ℂ, ∀ φ h, (∫ g, K φ g h * y g ∂μ) = L h φ := by
  refine ⟨fun h =>
    LinearMap.mkContinuous
      { toFun := fun φ => ∫ g, K φ g h * y g ∂μ
        map_add' := fun φ₁ φ₂ => by
          simp only [hK_add, add_mul]
          exact MeasureTheory.integral_add (hint φ₁ h) (hint φ₂ h)
        map_smul' := fun c φ => by
          simp only [RingHom.id_apply, smul_eq_mul, hK_smul, mul_assoc]
          exact MeasureTheory.integral_const_mul c _ }
      (M h * μ.real Set.univ)
      fun φ => by
        calc
          ‖∫ g, K φ g h * y g ∂μ‖
              ≤ ∫ _g, M h * ‖φ‖ ∂μ :=
            MeasureTheory.norm_integral_le_of_norm_le (integrable_const _)
              (Filter.Eventually.of_forall fun g => hbound φ g h)
          _ = M h * μ.real Set.univ * ‖φ‖ := by
            rw [MeasureTheory.integral_const, smul_eq_mul]
            ring,
    fun _ _ => rfl⟩

/-- **Global Fubini seesaw adjointness**: for s-finite measures `μ` on `G` and `ν` on `H`,
if `(h, g) ↦ y' h * (K g h * y g)` is `(ν.prod μ)`-integrable, then
`∫ h, y' h * (∫ g, K g h * y g ∂μ) ∂ν = ∫ g, y g * (∫ h, K g h * y' h ∂ν) ∂μ`. -/
theorem gearBilinLift_seesaw_adjoint {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    (μ : Measure G) (ν : Measure H) [SFinite μ] [SFinite ν]
    (K : G → H → ℂ) (y : G → ℂ) (y' : H → ℂ)
    (hint : Integrable (fun p : H × G => y' p.1 * (K p.2 p.1 * y p.2)) (ν.prod μ)) :
    (∫ h, y' h * (∫ g, K g h * y g ∂μ) ∂ν) =
      ∫ g, y g * (∫ h, K g h * y' h ∂ν) ∂μ := by
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  ring

end BilinearLift

/-! ## 5. Cyclic-Shift Halving Decay, ENNReal Cauchy–Schwarz, Euler Derivative Induction & Circle Mean -/

section HalvingEulerCircle

/-- **Cyclic halving fixed-point bound**: if `f : X → ℝ` is bounded above by `B`, `c ≥ 0`,
and every non-negative upper bound `M` of `f` forces `f x ≤ M / 2 ∨ f x ≤ c` pointwise,
then `f x ≤ c` for all `x`. -/
theorem gear_halving_bound {X : Type*} {f : X → ℝ} {c B : ℝ}
    (hB : ∀ x, f x ≤ B) (hc : 0 ≤ c)
    (h : ∀ M ≥ 0, (∀ x, f x ≤ M) → ∀ x, f x ≤ M / 2 ∨ f x ≤ c) (x : X) : f x ≤ c := by
  have hbdd : BddAbove (Set.range f) := ⟨B, Set.forall_mem_range.2 hB⟩
  have hle : ∀ y, f y ≤ iSup f := le_ciSup hbdd
  have hsup : iSup f ≤ max (|iSup f| / 2) c := by
    refine Real.iSup_le
      (fun y => le_max_iff.2 (h |iSup f| (abs_nonneg _)
        (fun z => (hle z).trans (le_abs_self _)) y)) ?_
    exact le_max_of_le_right hc
  have h1 : iSup f ≤ c := by
    rcases le_max_iff.1 hsup with hhalf | hc'
    · by_cases hpos : 0 ≤ iSup f
      · rw [abs_of_nonneg hpos] at hhalf
        linarith
      · linarith
    · exact hc'
  exact (hle x).trans h1

/-- **ENNReal Cauchy–Schwarz inequality**: if `f, g` are a.e. measurable and `h x ^ 2 ≤ f x * g x`
everywhere, then `(∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ)`. -/
theorem gear_sq_lintegral_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {f g h : Z → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (e : ∀ x, h x ^ 2 ≤ f x * g x) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have hle : ∀ x, h x ≤ f x ^ ((2 : ℝ)⁻¹) * g x ^ ((2 : ℝ)⁻¹) := fun x => by
    have h1 : (h x) ^ (2 : ℝ) ≤ f x * g x := by
      simpa [ENNReal.rpow_two] using e x
    have h2 := (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).2 h1
    simpa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)] using h2
  have hstep : ∫⁻ x, h x ∂μ ≤ (∫⁻ x, f x ∂μ) ^ ((2 : ℝ)⁻¹) * (∫⁻ x, g x ∂μ) ^ ((2 : ℝ)⁻¹) := by
    calc
      ∫⁻ x, h x ∂μ ≤ ∫⁻ x, f x ^ ((2 : ℝ)⁻¹) * g x ^ ((2 : ℝ)⁻¹) ∂μ :=
        MeasureTheory.lintegral_mono hle
      _ ≤ (∫⁻ x, f x ∂μ) ^ ((2 : ℝ)⁻¹) * (∫⁻ x, g x ∂μ) ^ ((2 : ℝ)⁻¹) :=
        ENNReal.lintegral_mul_norm_pow_le hf hg
          (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hsq : (∫⁻ x, h x ∂μ) ^ (2 : ℝ) ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
    rw [← ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    exact hstep
  simpa [ENNReal.rpow_two] using hsq

/-- **Euler cyclic homogeneous partial-derivative induction**: on `MvPolynomial ι ℂ` (finite `ι`),
any submodule `S` containing `1` and closed under `P ↦ X j * P` (for `P` killed by all `∂_i`
with `r i j`) contains every `r`-harmonic polynomial (`∀ i j, r i j → ∂_i (∂_j P) = 0`), by
Euler's identity `n • P = ∑ j, X j * ∂_j P`. -/
theorem gear_euler_harmonic_induction {ι : Type*} [Fintype ι] {r : ι → ι → Prop}
    (S : Submodule ℂ (MvPolynomial ι ℂ)) (h1 : 1 ∈ S)
    (hstep : ∀ j, ∀ P ∈ S, (∀ i, r i j → MvPolynomial.pderiv i P = 0) → MvPolynomial.X j * P ∈ S)
    (P : MvPolynomial ι ℂ)
    (hP : ∀ i j, r i j → MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0) : P ∈ S := by
  have hpderiv_hom : ∀ (m : ℕ) (k : ι) (Q : MvPolynomial ι ℂ),
      MvPolynomial.pderiv k (MvPolynomial.homogeneousComponent (m + 1) Q) =
        MvPolynomial.homogeneousComponent m (MvPolynomial.pderiv k Q) := fun m k Q => by
    ext d
    simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_homogeneousComponent]
    have hsum : (d + Finsupp.single k 1).degree = d.degree + 1 := by
      rw [map_add]
      simp [Finsupp.degree_apply]
    split_ifs <;> first | rfl | omega | simp
  rw [← MvPolynomial.sum_homogeneousComponent P]
  refine Submodule.sum_mem S fun n _hn => ?_
  clear _hn
  induction n generalizing P with
  | zero =>
    rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_smul_one]
    exact S.smul_mem _ h1
  | succ n ih =>
    have hne : ((n.succ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    rw [← S.smul_mem_iff hne]
    have heuler := (MvPolynomial.homogeneousComponent_isHomogeneous n.succ P).sum_X_mul_pderiv
    rw [← Nat.cast_smul_eq_nsmul ℂ] at heuler
    rw [← heuler]
    refine Submodule.sum_mem S fun j _ => ?_
    rw [hpderiv_hom n j P]
    refine hstep j _ (ih (MvPolynomial.pderiv j P) fun i k hik => ?_) fun i hij => ?_
    · rw [MvPolynomial.pderiv_comm (R := ℂ) k j, MvPolynomial.pderiv_comm (R := ℂ) i j,
        hP i k hik, map_zero]
    · have hp : MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0 := hP i j hij
      cases n with
      | zero =>
        rw [MvPolynomial.homogeneousComponent_zero]
        simp
      | succ m =>
        rw [hpderiv_hom m i (MvPolynomial.pderiv j P), hp, map_zero]

/-- **Measure-preserving circle mean invariance**: if `T : UnitAddCircle → W → W` is jointly
measurable and each `T θ` preserves an s-finite measure `μ`, then integrating any `μ`-integrable
`f : W → ℂ` equals integrating its circle average `g x = ∫ θ, f (T θ x)`. -/
theorem gear_integral_eq_of_circle_mean {W : Type*} [MeasurableSpace W]
    {μ : Measure W} [SFinite μ] {f g : W → ℂ} {T : UnitAddCircle → W → W}
    (hT : ∀ θ, μ.map (T θ) = μ) (hi : Integrable f μ)
    (h : ∀ x, (∫ θ : UnitAddCircle, f (T θ x)) = g x)
    (hmeas : Measurable T.uncurry) : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
  have hmp : MeasurePreserving (fun p : UnitAddCircle × W => (p.1, T p.1 p.2))
      ((volume : Measure UnitAddCircle).prod μ) ((volume : Measure UnitAddCircle).prod μ) :=
    (MeasurePreserving.id (volume : Measure UnitAddCircle)).skew_product hmeas
      (Filter.Eventually.of_forall hT)
  have hprod : Integrable (fun p : UnitAddCircle × W => f p.2)
      ((volume : Measure UnitAddCircle).prod μ) := hi.comp_snd (volume : Measure UnitAddCircle)
  have hcomp : Integrable (Function.uncurry fun (θ : UnitAddCircle) (x : W) => f (T θ x))
      ((volume : Measure UnitAddCircle).prod μ) := hmp.integrable_comp_of_integrable hprod
  have hswap := MeasureTheory.integral_integral_swap hcomp
  have hmean : ∫ θ : UnitAddCircle, ∫ x, f (T θ x) ∂μ = ∫ x, f x ∂μ := by
    have hinner : ∀ θ, (∫ x, f (T θ x) ∂μ) = ∫ x, f x ∂μ := fun θ => by
      have hm : Measurable (T θ) := hmeas.comp (measurable_const.prodMk measurable_id)
      calc
        (∫ x, f (T θ x) ∂μ) = ∫ x, f x ∂(μ.map (T θ)) :=
          (MeasureTheory.integral_map hm.aemeasurable
            ((hT θ).symm ▸ hi.aestronglyMeasurable)).symm
        _ = ∫ x, f x ∂μ := by rw [hT θ]
    simp_rw [hinner]
    simp [MeasureTheory.integral_const, Measure.real]
  calc
    (∫ x, f x ∂μ) = ∫ θ : UnitAddCircle, ∫ x, f (T θ x) ∂μ := hmean.symm
    _ = ∫ x, (∫ θ : UnitAddCircle, f (T θ x)) ∂μ := hswap
    _ = ∫ x, g x ∂μ := MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h)

/-- **Holomorphic unit-circle mean value theorem**: if `f : ℂ → ℂ` is complex differentiable on
the closed unit disc, its Haar integral over `UnitAddCircle` equals `f 0`. -/
theorem gear_integral_toCircle {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 |(1 : ℝ)|)) :
    (∫ θ : UnitAddCircle, f θ.toCircle) = f 0 := by
  have havg := (hf.diffContOnCl_ball .rfl).circleAverage
  rw [Real.circleAverage] at havg
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => f (Complex.exp ((t : ℂ) * Complex.I))) (a := (0 : ℝ)) (b := 1)
    (c := 2 * Real.pi) (by positivity)
  simpa [AddCircle.toCircle, Circle.coe_exp, circleMap, ← AddCircle.intervalIntegral_preimage 1 0,
    mul_assoc, Complex.real_smul] using hcomp.trans (by simpa [circleMap, Complex.real_smul,
    mul_inv, mul_comm, mul_left_comm, mul_assoc] using havg)

end HalvingEulerCircle

/-! ## 6. Holomorphic Gaussian Reproducing Integral, Weighted Gaussian & Rescaled L² Decay -/

section ReproducingGaussian

/-- **Direct Leibniz holomorphic reproducing integral**: for finite `n`, any measure `μ` on
`n → ℂ` with `OpensMeasurableSpace`, and any a.e. strongly measurable `g : (n → ℂ) → ℂ` with
super-exponential decay `∀ R : ℝ, Integrable (fun w => Real.exp (R * ‖w‖) * ‖g w‖) μ`,
the Bargmann–Fock reproducing integral `y ↦ ∫ w, exp (∑ p, y p * conj (w p)) * g w ∂μ`
is entire (`Differentiable ℂ`). -/
theorem gear_differentiable_exp_inner_integral {n : Type*} [Fintype n]
    [MeasurableSpace (n → ℂ)] [OpensMeasurableSpace (n → ℂ)]
    {μ : Measure (n → ℂ)} {g : (n → ℂ) → ℂ}
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_exp : ∀ R : ℝ, Integrable (fun w => Real.exp (R * ‖w‖) * ‖g w‖) μ) :
    Differentiable ℂ (fun y : n → ℂ =>
      ∫ w, Complex.exp (∑ p : n, y p * conj (w p)) * g w ∂μ) := by
  intro y₀
  let L : (n → ℂ) → (n → ℂ) →L[ℂ] ℂ := fun w =>
    ∑ p : n, conj (w p) • ContinuousLinearMap.proj (R := ℂ) p
  let F : (n → ℂ) → (n → ℂ) → ℂ := fun y w => Complex.exp (∑ p : n, y p * conj (w p)) * g w
  let F' : (n → ℂ) → (n → ℂ) → (n → ℂ) →L[ℂ] ℂ := fun y w =>
    (Complex.exp (∑ p : n, y p * conj (w p)) * g w) • L w
  let C : ℝ := Fintype.card n
  let R₀ : ℝ := C * (‖y₀‖ + 1)
  let bound : (n → ℂ) → ℝ := fun w => (C * Real.exp ((R₀ + 1) * ‖w‖)) * ‖g w‖
  have hL_apply : ∀ (w v : n → ℂ), L w v = ∑ p : n, v p * conj (w p) := fun w v => by
    simp [L, mul_comm]
  have hL_norm : ∀ (w : n → ℂ), ‖L w‖ ≤ C * ‖w‖ := fun w => by
    calc
      ‖L w‖ ≤ ∑ p : n, ‖conj (w p) • ContinuousLinearMap.proj (R := ℂ) p‖ := norm_sum_le _ _
      _ ≤ ∑ _p : n, ‖w‖ := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_smul, RCLike.norm_conj]
          have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ) p‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
              simpa using norm_le_pi_norm v p
          calc
            ‖w p‖ * ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ) p‖
                ≤ ‖w p‖ * 1 := mul_le_mul_of_nonneg_left hproj (norm_nonneg _)
            _ ≤ ‖w‖ := by simpa using norm_le_pi_norm w p
      _ = C * ‖w‖ := by simp [C]
  have hL_cont : Continuous L := by
    dsimp only [L]
    fun_prop
  have hexp_bound : ∀ (y w : n → ℂ), y ∈ Metric.ball y₀ 1 →
      ‖Complex.exp (∑ p : n, y p * conj (w p))‖ ≤ Real.exp (R₀ * ‖w‖) := fun y w hy => by
    have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have hd : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - y₀) y₀
      linarith
    calc
      ‖Complex.exp (∑ p : n, y p * conj (w p))‖
          = Real.exp (∑ p : n, y p * conj (w p)).re := Complex.norm_exp _
      _ ≤ Real.exp ‖∑ p : n, y p * conj (w p)‖ := Real.exp_le_exp.2 (Complex.re_le_norm _)
      _ ≤ Real.exp (R₀ * ‖w‖) := by
          refine Real.exp_le_exp.2 ?_
          calc
            ‖∑ p : n, y p * conj (w p)‖
                ≤ ∑ p : n, ‖y p * conj (w p)‖ := norm_sum_le _ _
            _ ≤ ∑ _p : n, (‖y₀‖ + 1) * ‖w‖ := by
                refine Finset.sum_le_sum fun p _ => ?_
                rw [norm_mul, RCLike.norm_conj]
                exact mul_le_mul ((norm_le_pi_norm y p).trans hy_norm)
                  (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
            _ = R₀ * ‖w‖ := by simp [R₀, C, mul_assoc]
  have hF_meas : ∀ (y : n → ℂ), AEStronglyMeasurable (F y) μ := fun y =>
    (Complex.continuous_exp.comp (continuous_finsetSum _ fun p _ =>
      continuous_const.mul (Complex.continuous_conj.comp (continuous_apply p)))).aestronglyMeasurable.mul
      hg_meas
  have hF'_meas : AEStronglyMeasurable (F' y₀) μ :=
    (hF_meas y₀).smul hL_cont.aestronglyMeasurable
  have hF_int : Integrable (F y₀) μ := by
    refine (hg_exp R₀).mono' (hF_meas y₀) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hexp_bound y₀ w (Metric.mem_ball_self zero_lt_one)) (norm_nonneg _)
  have hbound_int : Integrable bound μ := by
    have := (hg_exp (R₀ + 1)).const_mul C
    simpa [bound, mul_assoc] using this
  have hF'_bound : ∀ᵐ w ∂μ, ∀ y ∈ Metric.ball y₀ 1, ‖F' y w‖ ≤ bound w :=
    Filter.Eventually.of_forall fun w y hy => by
      dsimp only [F', bound]
      rw [norm_smul, norm_mul]
      have hw_exp : ‖w‖ ≤ Real.exp ‖w‖ := by
        linarith [Real.add_one_le_exp ‖w‖]
      calc
        ‖Complex.exp (∑ p : n, y p * conj (w p))‖ * ‖g w‖ * ‖L w‖
            ≤ Real.exp (R₀ * ‖w‖) * ‖g w‖ * (C * ‖w‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (hexp_bound y w hy) (norm_nonneg _))
                (hL_norm w) (norm_nonneg _) (by positivity)
        _ ≤ Real.exp (R₀ * ‖w‖) * ‖g w‖ * (C * Real.exp ‖w‖) := by
              gcongr
        _ = C * Real.exp ((R₀ + 1) * ‖w‖) * ‖g w‖ := by
              rw [add_mul, one_mul, Real.exp_add]
              ring
  have hderiv : ∀ᵐ w ∂μ, ∀ y ∈ Metric.ball y₀ 1, HasFDerivAt (fun z => F z w) (F' y w) y :=
    Filter.Eventually.of_forall fun w y _ => by
      have hL_eq : (fun z : n → ℂ => ∑ p : n, z p * conj (w p)) = ⇑(L w) :=
        funext fun z => (hL_apply w z).symm
      have hlin : HasFDerivAt (fun z : n → ℂ => ∑ p : n, z p * conj (w p)) (L w) y :=
        hL_eq ▸ (L w).hasFDerivAt (x := y)
      have hexp : HasFDerivAt (fun z : n → ℂ => Complex.exp (∑ p : n, z p * conj (w p)))
          (Complex.exp (∑ p : n, y p * conj (w p)) • L w) y := by
        have hcomp := (Complex.hasDerivAt_exp (∑ p : n, y p * conj (w p))).comp_hasFDerivAt y hlin
        exact hcomp
      have hmul := hexp.mul_const (g w)
      convert hmul using 1
      ext v
      simp [F', mul_assoc, mul_comm]
  exact ⟨_, hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y₀ zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bound hbound_int hderiv⟩

/-- **Weighted polynomial-times-Gaussian decay**: if `0 ≤ s`, `0 ≤ t`, `s ≤ (‖u‖ + 1) * t`
and `‖u‖ ^ 2 ≤ R`, then `s ^ N * Real.exp (-R / 2) ≤ Real.exp (N ^ 2) * t ^ N`. -/
theorem gear_pow_mul_gaussian_le {ι : Type*} [Fintype ι] (N : ℕ) {s t R : ℝ} {u : ι → ℂ}
    (h : s ≤ (‖u‖ + 1) * t) (hR : ‖u‖ ^ 2 ≤ R) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ N * Real.exp (-R / 2) ≤ Real.exp ((N : ℝ) ^ 2) * t ^ N := by
  have h1 : s ^ N ≤ ((‖u‖ + 1) * t) ^ N := pow_le_pow_left₀ hs h N
  have h2 : (‖u‖ + 1) ^ N ≤ Real.exp (N * ‖u‖) := by
    calc
      (‖u‖ + 1) ^ N ≤ (Real.exp ‖u‖) ^ N :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ‖u‖) N
      _ = Real.exp (N * ‖u‖) := (Real.exp_nat_mul ‖u‖ N).symm
  have hquad : (N : ℝ) * ‖u‖ + -R / 2 ≤ (N : ℝ) ^ 2 := by
    have hsq : 0 ≤ ((N : ℝ) - ‖u‖ / 2) ^ 2 := sq_nonneg _
    nlinarith
  calc
    s ^ N * Real.exp (-R / 2)
        ≤ ((‖u‖ + 1) * t) ^ N * Real.exp (-R / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = ((‖u‖ + 1) ^ N * Real.exp (-R / 2)) * t ^ N := by rw [mul_pow]; ring
    _ ≤ (Real.exp (N * ‖u‖) * Real.exp (-R / 2)) * t ^ N := by
          gcongr
    _ = Real.exp ((N : ℝ) * ‖u‖ + -R / 2) * t ^ N := by rw [← Real.exp_add]
    _ ≤ Real.exp ((N : ℝ) ^ 2) * t ^ N := by
          gcongr

/-- **Gaussian-rescaled `L²` matrix-coefficient decay**: abstract analytic engine behind
degree-uniform decay of Heisenberg/oscillator matrix coefficients. For any integrand `F`
pointwise bounded by `‖v (σ *ᵥ x + y)‖ * ‖v x‖` and any operator norm bound `S ≥ 1` of `σ`,
rescales `x ↦ c⁻¹ • x` with `c = √(n / A + 1)` and splits via weighted AM–GM `2ab ≤ a² + b²`. -/
theorem gear_gaussian_rescaled_decay_integral {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℂ)}
    (F v : (ι → ℂ) → ℂ) (σ : Matrix ι ι ℂ) (y : ι → ℂ) (S : ℝ) (d A n : ℕ)
    (hA : d + Fintype.card ι ≤ A) (h0 : A ≠ 0) (hy : 0 < ‖WithLp.toLp 2 y‖)
    (hS1 : 1 ≤ S)
    (hS_mul : ∀ x : ι → ℂ, ‖WithLp.toLp 2 (σ *ᵥ x)‖ ≤ S * ‖WithLp.toLp 2 x‖)
    (hF_le : ∀ x, ‖F x‖ ≤ ‖v (σ *ᵥ x + y)‖ * ‖v x‖)
    (hmp_shift : MeasurePreserving (fun x => σ *ᵥ x + y) μ μ)
    (hscale_meas : ∀ c : ℝ, 0 < c →
      Integrable (fun x => ‖v (c⁻¹ • x)‖ ^ 2) μ ∧
        (∫ x, ‖v (c⁻¹ • x)‖ ^ 2 ∂μ) = (c ^ 2) ^ Fintype.card ι * ∫ x, ‖v x‖ ^ 2 ∂μ)
    (hscale_v : ∀ x,
      let c := Real.sqrt ((n : ℝ) / A + 1)
      ‖v (c⁻¹ • x)‖ =
        ‖v x‖ * Real.exp (‖WithLp.toLp 2 x‖ ^ 2 / ((n : ℝ) + A) / 2) ^ n / |c| ^ d) :
    ‖∫ x, F x ∂μ‖ ≤
      S ^ (2 * n) * (∫ x, ‖v x‖ ^ 2 ∂μ) * (4 * ((A : ℝ) + n)) ^ n *
        ‖WithLp.toLp 2 y‖⁻¹ ^ (2 * n) := by
  let c : ℝ := Real.sqrt ((n : ℝ) / A + 1)
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
  have hS_pos : (0 : ℝ) < S := by linarith
  have hc_sq : c ^ 2 = (n : ℝ) / A + 1 := Real.sq_sqrt (by positivity)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc_abs : |c| = c := abs_of_pos hc_pos
  have hci := hscale_meas c hc_pos
  have hj : Integrable (fun x => ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2) μ :=
    hmp_shift.integrable_comp_of_integrable hci.1
  let K : ℝ := (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) ^ n /
    (c ^ 2) ^ Fintype.card ι / 2
  have hpw : ∀ x : ι → ℂ,
      ‖F x‖ ≤ (‖v (c⁻¹ • x)‖ ^ 2 + ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2) * K := by
    intro x
    refine (hF_le x).trans ?_
    have h1 := hscale_v x
    have h2 := hscale_v (σ *ᵥ x + y)
    dsimp only at h1 h2
    rw [hc_abs] at h1 h2
    let u : ℝ := (‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 (σ *ᵥ x + y)‖ ^ 2) / (2 * ((A : ℝ) + n))
    have hexp_prod :
        Real.exp (‖WithLp.toLp 2 x‖ ^ 2 / ((n : ℝ) + A) / 2) ^ n *
          Real.exp (‖WithLp.toLp 2 (σ *ᵥ x + y)‖ ^ 2 / ((n : ℝ) + A) / 2) ^ n =
        Real.exp u ^ n := by
      rw [← mul_pow, ← Real.exp_add]
      congr 2
      dsimp only [u]
      have hAn_ne : ((n : ℝ) + A) ≠ 0 := by positivity
      have hAn_ne' : ((A : ℝ) + n) ≠ 0 := by positivity
      field_simp [hAn_ne, hAn_ne']
      ring
    have hprod_id :
        ‖v (σ *ᵥ x + y)‖ * ‖v x‖ =
          (‖v (c⁻¹ • x)‖ * ‖v (c⁻¹ • (σ *ᵥ x + y))‖) * ((c ^ 2) ^ d / Real.exp u ^ n) := by
      have hmul : ‖v (c⁻¹ • x)‖ * ‖v (c⁻¹ • (σ *ᵥ x + y))‖ =
          (‖v (σ *ᵥ x + y)‖ * ‖v x‖) * (Real.exp u ^ n / (c ^ 2) ^ d) := by
        rw [h1, h2]
        have hc_pow : c ^ d * c ^ d = (c ^ 2) ^ d := by rw [← mul_pow, sq]
        have hpos_cd : (c ^ d) ≠ 0 := by positivity
        have hpos_c2d : (c ^ 2) ^ d ≠ 0 := by positivity
        rw [← hexp_prod, ← hc_pow]
        field_simp [hpos_cd]
      rw [hmul]
      have hpos1 : (c ^ 2) ^ d ≠ 0 := by positivity
      have hpos2 : Real.exp u ^ n ≠ 0 := by positivity
      field_simp [hpos1, hpos2]
    have hc_pow_le : (c ^ 2) ^ (d + Fintype.card ι) ≤ (Real.exp 1) ^ n := by
      have hstep1 : (c ^ 2) ^ (d + Fintype.card ι) ≤ (c ^ 2) ^ A :=
        pow_le_pow_right₀ (by rw [hc_sq]; linarith [show (0 : ℝ) ≤ (n : ℝ) / A by positivity]) hA
      have hstep2 : (c ^ 2) ^ A ≤ (Real.exp ((n : ℝ) / A)) ^ A := by
        refine pow_le_pow_left₀ (by positivity) ?_ A
        rw [hc_sq]
        exact Real.add_one_le_exp _
      have hstep3 : (Real.exp ((n : ℝ) / A)) ^ A = (Real.exp 1) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one]
        congr 1
        field_simp [hA_pos.ne']
      exact (hstep1.trans hstep2).trans_eq hstep3
    have htri : ‖WithLp.toLp 2 y‖ ^ 2 ≤
        2 * S ^ 2 * (‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 (σ *ᵥ x + y)‖ ^ 2) := by
      have hsub : WithLp.toLp 2 y = WithLp.toLp 2 (σ *ᵥ x + y) - WithLp.toLp 2 (σ *ᵥ x) := by
        ext i; simp
      have hnorm0 : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 (σ *ᵥ x + y)‖ + ‖WithLp.toLp 2 (σ *ᵥ x)‖ := by
        rw [hsub]; exact norm_sub_le _ _
      have hnorm : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 (σ *ᵥ x + y)‖ + S * ‖WithLp.toLp 2 x‖ := by
        linarith [hS_mul x]
      have hsq1 : ‖WithLp.toLp 2 y‖ ^ 2 ≤
          (‖WithLp.toLp 2 (σ *ᵥ x + y)‖ + S * ‖WithLp.toLp 2 x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hsq2 : (‖WithLp.toLp 2 (σ *ᵥ x + y)‖ + S * ‖WithLp.toLp 2 x‖) ^ 2 ≤
          2 * (‖WithLp.toLp 2 (σ *ᵥ x + y)‖ ^ 2 + (S * ‖WithLp.toLp 2 x‖) ^ 2) := by
        nlinarith [sq_nonneg (‖WithLp.toLp 2 (σ *ᵥ x + y)‖ - S * ‖WithLp.toLp 2 x‖)]
      have hSsq : (1 : ℝ) ≤ S ^ 2 := by nlinarith
      nlinarith [mul_pow S ‖WithLp.toLp 2 x‖ 2, sq_nonneg ‖WithLp.toLp 2 (σ *ᵥ x + y)‖]
    have hu_lower : ‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2) ≤ u := by
      dsimp only [u]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < (A : ℝ) + n by positivity]
    have hexp_lower : Real.exp 1 * (‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2)) ≤
        Real.exp u :=
      (mul_le_mul_of_nonneg_left hu_lower (Real.exp_nonneg 1)).trans Real.exp_one_mul_le_exp
    have hfactor : (c ^ 2) ^ d / Real.exp u ^ n ≤ 2 * K := by
      have hpow_lower : (Real.exp 1) ^ n *
          (‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2)) ^ n ≤ Real.exp u ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hexp_lower n
      have hcomb : (c ^ 2) ^ (d + Fintype.card ι) *
          (‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2)) ^ n ≤ Real.exp u ^ n :=
        (mul_le_mul_of_nonneg_right hc_pow_le (by positivity)).trans hpow_lower
      have h2K : 2 * K = (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) ^ n /
          (c ^ 2) ^ Fintype.card ι := by
        dsimp only [K]; ring
      rw [h2K, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add]
      have hinv : (‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2)) ^ n *
          (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) ^ n = 1 := by
        rw [← mul_pow]
        have h1' : ‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2) *
            (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) = 1 := by
          field_simp [hy.ne', hS_pos.ne', (show (0 : ℝ) < (A : ℝ) + n by positivity).ne']
        rw [h1', one_pow]
      calc
        (c ^ 2) ^ (d + Fintype.card ι)
            = (c ^ 2) ^ (d + Fintype.card ι) *
                ((‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2)) ^ n *
                  (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) ^ n) := by
              rw [hinv, mul_one]
        _ = ((c ^ 2) ^ (d + Fintype.card ι) *
              (‖WithLp.toLp 2 y‖ ^ 2 / (4 * ((A : ℝ) + n) * S ^ 2)) ^ n) *
              (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) ^ n := by ring
        _ ≤ Real.exp u ^ n * (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) ^ n :=
              mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = (4 * ((A : ℝ) + n) * (S / ‖WithLp.toLp 2 y‖) ^ 2) ^ n * Real.exp u ^ n := mul_comm _ _
    have hamgm : ‖v (c⁻¹ • x)‖ * ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ≤
        (‖v (c⁻¹ • x)‖ ^ 2 + ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2) / 2 := by
      linarith [two_mul_le_add_sq ‖v (c⁻¹ • x)‖ ‖v (c⁻¹ • (σ *ᵥ x + y))‖]
    rw [hprod_id]
    calc
      (‖v (c⁻¹ • x)‖ * ‖v (c⁻¹ • (σ *ᵥ x + y))‖) * ((c ^ 2) ^ d / Real.exp u ^ n)
          ≤ ((‖v (c⁻¹ • x)‖ ^ 2 + ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2) / 2) * (2 * K) :=
        mul_le_mul hamgm hfactor (by positivity) (by positivity)
      _ = (‖v (c⁻¹ • x)‖ ^ 2 + ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2) * K := by ring
  have hshift_eq : (∫ x, ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2 ∂μ) = ∫ x, ‖v (c⁻¹ • x)‖ ^ 2 ∂μ := by
    calc
      (∫ x, ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2 ∂μ)
          = ∫ x, ‖v (c⁻¹ • x)‖ ^ 2 ∂(μ.map (fun x => σ *ᵥ x + y)) :=
        (MeasureTheory.integral_map hmp_shift.measurable.aemeasurable
          (hmp_shift.map_eq.symm ▸ hci.1.aestronglyMeasurable)).symm
      _ = ∫ x, ‖v (c⁻¹ • x)‖ ^ 2 ∂μ := by rw [hmp_shift.map_eq]
  calc
    ‖∫ x, F x ∂μ‖
        ≤ ∫ x, (‖v (c⁻¹ • x)‖ ^ 2 + ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2) * K ∂μ :=
      MeasureTheory.norm_integral_le_of_norm_le ((hci.1.add hj).mul_const K)
        (Filter.Eventually.of_forall hpw)
    _ = ((∫ x, ‖v (c⁻¹ • x)‖ ^ 2 ∂μ) + ∫ x, ‖v (c⁻¹ • (σ *ᵥ x + y))‖ ^ 2 ∂μ) * K := by
          rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_add hci.1 hj]
    _ = (2 * ((c ^ 2) ^ Fintype.card ι * ∫ x, ‖v x‖ ^ 2 ∂μ)) * K := by
          rw [hshift_eq, hci.2]; ring
    _ = S ^ (2 * n) * (∫ x, ‖v x‖ ^ 2 ∂μ) * (4 * ((A : ℝ) + n)) ^ n *
          ‖WithLp.toLp 2 y‖⁻¹ ^ (2 * n) := by
          dsimp only [K]
          have hc_ne : (c ^ 2) ^ Fintype.card ι ≠ 0 := by positivity
          have hy_ne : ‖WithLp.toLp 2 y‖ ≠ 0 := hy.ne'
          simp only [mul_pow, div_pow, ← pow_mul, inv_pow, mul_comm 2 n]
          field_simp [hc_ne, hy_ne]

end ReproducingGaussian

end Gear.ThetaCalculus
