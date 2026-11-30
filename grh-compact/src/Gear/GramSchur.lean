import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic
import Gear.CyclicCalculus

/-!
# Gear Gram–Schur, Cayley Coordinates & Critical-Axis Flush (Lean 4.35 Port)

Ported from `PrincipiaDiscreta` (`Ch2_AxisSyncGram`, `Ch2_MellinGramBridge` Sec. 7,
`Ch1_OriginFlush` Sec. 4).
Provides:
1. Dyadic Gram Frobenius tensor sum (`gearDyadSum`), Hilbert–Schmidt Gram inner-product
   identity (`inner_gearDyadSum`), group-invariant double inner sum (`gearInner_sum_sum_eq_card_mul`),
   Hilbert–Schmidt trace/projection bound (`gearFinrank_sub_le_re_inner_dyadSum`),
   group-averaged dyadic variance-to-spread theorem (`gearExists_translate_spread_of_dyadSum`),
   and Wolsey logarithmic greedy covering (`GearIsSpread`, `gearExists_few_translates`).
2. Weighted `L²` Young energy bound (`gearWeighted_norm_sq_add_le`) and left-invariant group
   measure-theoretic Schur test (`gearSchur_test_lintegral_sq_le`).
3. Cayley transform `cayley s = 1 - 1 / s` and its exact unit-circle characterization of the
   critical line `Re s = 1/2 ↔ ‖cayley s‖ = 1` and right half-plane `Re s > 1/2 ↔ ‖cayley s‖ < 1`.
4. Complex critical-axis origin flush (`criticalAxisFlushC`) and reflection (`axisReflC`),
   where zero residue `criticalAxisFlushC.residue s = 0 ↔ s.re = 1 / 2`.

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.GramSchur

open scoped BigOperators InnerProductSpace TensorProduct
open Complex Finset InnerProductSpace WithLp Gear.CyclicCalculus

/-! ## 1. Dyadic Gram Tensor & Frobenius Inner-Product Identity -/

/-- Dyadic Gram tensor sum `∑_x v̄_x ⊗ v_x` relative to an orthonormal basis `b`. -/
def gearDyadSum {H m n : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype m] [Fintype n] (b : OrthonormalBasis m ℂ H) (v : n → H) :
    EuclideanSpace ℂ m ⊗[ℂ] H :=
  ∑ x, toLp 2 (fun i => ⟪v x, b i⟫_ℂ) ⊗ₜ[ℂ] v x

/-- Gram–Frobenius inner-product identity:
`⟪gearDyadSum b v, gearDyadSum b w⟫ = ∑ x, ∑ y, ‖⟪w y, v x⟫‖²`. -/
theorem inner_gearDyadSum {H m n l : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype m] [Fintype n] [Fintype l] (b : OrthonormalBasis m ℂ H)
    (v : n → H) (w : l → H) :
    ⟪gearDyadSum b v, gearDyadSum b w⟫_ℂ = ∑ x, ∑ y, (‖⟪w y, v x⟫_ℂ‖ : ℂ) ^ 2 := by
  simp only [gearDyadSum, sum_inner, inner_sum, TensorProduct.inner_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hcoord : ⟪toLp 2 (fun i => ⟪v x, b i⟫_ℂ), toLp 2 (fun i => ⟪w y, b i⟫_ℂ)⟫_ℂ =
      ⟪w y, v x⟫_ℂ := by
    rw [PiLp.inner_apply]
    simpa [inner_conj_symm] using b.sum_inner_mul_inner (w y) (v x)
  rw [hcoord, ← inner_conj_symm (v x) (w y), Complex.mul_conj']

/-! ## 2. Cayley Coordinates (`Ch2_MellinGramBridge` Sec. 7) -/

/-- Cayley coordinate `z(s) = 1 - 1 / s` mapping the critical line `Re s = 1/2` to the unit
circle `|z| = 1` and the half-plane `Re s > 1/2` to the open unit disk `|z| < 1`. -/
def cayley (s : ℂ) : ℂ := 1 - 1 / s

theorem cayley_eq {s : ℂ} (hs : s ≠ 0) : cayley s = (s - 1) / s := by
  unfold cayley
  field_simp [hs]

theorem norm_cayley {s : ℂ} (hs : s ≠ 0) : ‖cayley s‖ = ‖s - 1‖ / ‖s‖ := by
  rw [cayley_eq hs, norm_div]

theorem normSq_sub_one_sub_normSq (s : ℂ) :
    Complex.normSq (s - 1) - Complex.normSq s = 1 - 2 * s.re := by
  simp [Complex.normSq_apply]
  ring

/-- **Critical line = Cayley unit circle** (`Ch2_MellinGramBridge.norm_cayley_eq_one_iff`):
for `s ≠ 0`, `Re s = 1/2 ↔ ‖cayley s‖ = 1`. -/
theorem norm_cayley_eq_one_iff {s : ℂ} (hs : s ≠ 0) :
    s.re = 1 / 2 ↔ ‖cayley s‖ = 1 := by
  rw [norm_cayley hs, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hs)]
  have hsq : ‖s - 1‖ = ‖s‖ ↔ Complex.normSq (s - 1) = Complex.normSq s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  rw [hsq]
  have hsub := normSq_sub_one_sub_normSq s
  constructor <;> intro h <;> linarith

/-- **Right half-plane = open Cayley unit disk** (`Ch2_MellinGramBridge.norm_cayley_lt_one_iff`):
for `s ≠ 0`, `Re s > 1/2 ↔ ‖cayley s‖ < 1`. -/
theorem norm_cayley_lt_one_iff {s : ℂ} (hs : s ≠ 0) :
    1 / 2 < s.re ↔ ‖cayley s‖ < 1 := by
  rw [norm_cayley hs, div_lt_one (norm_pos_iff.mpr hs)]
  have hsq : ‖s - 1‖ < ‖s‖ ↔ Complex.normSq (s - 1) < Complex.normSq s := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  rw [hsq]
  have hsub := normSq_sub_one_sub_normSq s
  constructor <;> intro h <;> linarith

/-- **Left half-plane = exterior of Cayley unit disk**: for `s ≠ 0`, `Re s < 1/2 ↔ 1 < ‖cayley s‖`. -/
theorem one_lt_norm_cayley_iff {s : ℂ} (hs : s ≠ 0) :
    s.re < 1 / 2 ↔ 1 < ‖cayley s‖ := by
  rw [norm_cayley hs, one_lt_div (norm_pos_iff.mpr hs)]
  have hsq : ‖s‖ < ‖s - 1‖ ↔ Complex.normSq s < Complex.normSq (s - 1) := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  rw [hsq]
  have hsub := normSq_sub_one_sub_normSq s
  constructor <;> intro h <;> linarith

/-- Functional-equation inversion in Cayley coordinates: `z(1 - s) = (z(s))⁻¹`. -/
theorem cayley_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    cayley (1 - s) = (cayley s)⁻¹ := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [cayley_eq h1s, cayley_eq hs0, inv_div]
  field_simp [h1s, hs0, sub_ne_zero.mpr hs1]
  ring

theorem cayley_conj (s : ℂ) : cayley (starRingEnd ℂ s) = starRingEnd ℂ (cayley s) := by
  simp [cayley]

/-- On the critical line `Re s = 1/2`, `z(1 - s) = conj (z(s))`. -/
theorem cayley_one_sub_of_re_half {s : ℂ} (hs : s.re = 1 / 2) :
    cayley (1 - s) = starRingEnd ℂ (cayley s) := by
  have heq : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]; norm_num
    · simp
  rw [heq, cayley_conj]

/-! ## 3. Critical-Axis Origin Flush (`Ch1_OriginFlush` Sec. 4 on `ℂ`) -/

/-- Critical-axis origin flush on `ℂ`: projects `s` onto its imaginary height `Im s` and lifts
`y ↦ 1/2 + i y`. Its fixed points are the critical line `Re s = 1/2`, and its residue is
`Re s - 1/2`. -/
def criticalAxisFlushC : OriginFlush ℂ ℝ where
  proj s := s.im
  lift y := ⟨1 / 2, y⟩
  proj_lift _ := rfl

theorem criticalAxisFlushC_flush (s : ℂ) :
    criticalAxisFlushC.flush s = ⟨1 / 2, s.im⟩ := rfl

theorem criticalAxisFlushC_residue (s : ℂ) :
    criticalAxisFlushC.residue s = ⟨s.re - 1 / 2, 0⟩ := by
  apply Complex.ext <;> simp [OriginFlush.residue, criticalAxisFlushC_flush]

/-- Law 2 of `OriginFlush` on the critical line: `𝔯_{1/2}(s) = 0 ↔ Re s = 1/2`. -/
theorem criticalAxisFlushC_residue_zero_iff (s : ℂ) :
    criticalAxisFlushC.residue s = 0 ↔ s.re = 1 / 2 := by
  rw [criticalAxisFlushC_residue, Complex.ext_iff]
  simp [sub_eq_zero]

/-- Axis reflection across `Re s = 1/2`: `σ_{1/2}(s) = 1 - conj s = (1 - Re s) + i Im s`. -/
def axisReflC (s : ℂ) : ℂ := 1 - starRingEnd ℂ s

theorem axisReflC_involutive (s : ℂ) : axisReflC (axisReflC s) = s := by
  apply Complex.ext <;> simp [axisReflC]

theorem criticalAxisFlushC_refl (s : ℂ) :
    criticalAxisFlushC.flush (axisReflC s) = criticalAxisFlushC.flush s := by
  apply Complex.ext <;> simp [criticalAxisFlushC_flush, axisReflC]

theorem criticalAxisFlushC_residue_refl (s : ℂ) :
    criticalAxisFlushC.residue (axisReflC s) = -criticalAxisFlushC.residue s := by
  apply Complex.ext
  · simp [criticalAxisFlushC_residue, axisReflC]; ring
  · simp [criticalAxisFlushC_residue, axisReflC]

/-! ## 4. Hilbert–Schmidt Variance, Dyadic Spread, Wolsey Covering & Schur Test -/

/-- Group-invariant double inner sum: if `⟪u a, v b⟫ = f (a⁻¹ * b)` on a finite group `G`,
then `⟪∑ a, u a, ∑ a, v a⟫ = |G| * ∑ a, f a`. -/
theorem gearInner_sum_sum_eq_card_mul {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u v : G → H} (f : G → ℂ)
    (h : ∀ a b, ⟪u a, v b⟫_ℂ = f (a⁻¹ * b)) :
    ⟪∑ a, u a, ∑ a, v a⟫_ℂ = Fintype.card G * ∑ a, f a := by
  simp [↓sum_inner, inner_sum, h, (Group.mulLeft_bijective _).sum_comp]

/-- Hilbert–Schmidt trace and orthogonal-projection bound for dyadic Gram tensors:
if `P : ℂⁿ → H` is nearly isometric (`∑_x ‖(P*P - 1) e_x‖ ≤ ε`) and `P v - R (P v) ∈ A` for all
`v ∈ U`, then
`dim U - ε - ∑_x ‖R (P e_x)‖² ≤ Re ⟪gearDyadSum b (P e_·), gearDyadSum b (u_A)⟫`. -/
theorem gearFinrank_sub_le_re_inner_dyadSum {H m n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype m] [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis m ℂ H) (P : EuclideanSpace ℂ n →ₗ[ℂ] H)
    (R : Module.End ℂ H) (U : Submodule ℂ (EuclideanSpace ℂ n)) (A : Submodule ℂ H)
    {ε : ℝ} (k : ∑ x, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)‖ ≤ ε)
    (h : ∀ v ∈ U, P v - R (P v) ∈ A) :
    (Module.finrank ℂ U : ℝ) - ε - ∑ x, ‖R (P (EuclideanSpace.single x 1))‖ ^ 2 ≤
      (⟪gearDyadSum b (fun x => P (EuclideanSpace.single x 1)),
         gearDyadSum b (fun x => (stdOrthonormalBasis ℂ A x : H))⟫_ℂ).re := by
  classical
  have htr := congrArg Complex.re
    (LinearMap.trace_comp_comm' U.subtype
      (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
  let u := stdOrthonormalBasis ℂ U
  have hAproj : ∀ y : H,
      ∑ j, ‖⟪(stdOrthonormalBasis ℂ A j : H), y⟫_ℂ‖ ^ 2 = ‖A.starProjection y‖ ^ 2 := by
    intro y
    have h1 := (stdOrthonormalBasis ℂ A).sum_sq_norm_inner_right (A.orthogonalProjectionOnto y)
    have h2 : ∀ j, ⟪(stdOrthonormalBasis ℂ A j : H), y⟫_ℂ =
        ⟪stdOrthonormalBasis ℂ A j, A.orthogonalProjectionOnto y⟫_ℂ := fun j => by
      simp
    simp_rw [h2, h1]
    rfl
  have hB : ∀ T : Module.End ℂ H,
      ∑ j, ‖T (P (u j))‖ ^ 2 ≤ ∑ i, ‖T (P (EuclideanSpace.basisFun n ℂ i))‖ ^ 2 := by
    intro T
    simp_rw [← b.sum_sq_norm_inner_left]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsum : ∑ x : n, ‖⟪(T ∘ₗ P).adjoint (b i), EuclideanSpace.basisFun n ℂ x⟫_ℂ‖ ^ 2 =
        ‖(T ∘ₗ P).adjoint (b i)‖ ^ 2 :=
      (EuclideanSpace.basisFun n ℂ).sum_sq_norm_inner_left ((T ∘ₗ P).adjoint (b i))
    have hle : ∑ j, ‖⟪(u j : EuclideanSpace ℂ n), (T ∘ₗ P).adjoint (b i)⟫_ℂ‖ ^ 2 ≤
        ‖(T ∘ₗ P).adjoint (b i)‖ ^ 2 := by
      simpa using u.orthonormal.sum_inner_products_le ((T ∘ₗ P).adjoint (b i))
    have hconj : ∀ j, ‖⟪(T ∘ₗ P).adjoint (b i), (u j : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 =
        ‖⟪(u j : EuclideanSpace ℂ n), (T ∘ₗ P).adjoint (b i)⟫_ℂ‖ ^ 2 := fun j => by
      rw [← inner_conj_symm, norm_conj]
    have hrew1 : ∀ x, ‖⟪T (P (EuclideanSpace.basisFun n ℂ x)), b i⟫_ℂ‖ ^ 2 =
        ‖⟪(T ∘ₗ P).adjoint (b i), EuclideanSpace.basisFun n ℂ x⟫_ℂ‖ ^ 2 := fun x => by
      rw [← inner_conj_symm, norm_conj, ← LinearMap.comp_apply, ← LinearMap.adjoint_inner_left]
    have hrew2 : ∀ j, ‖⟪T (P (u j)), b i⟫_ℂ‖ ^ 2 =
        ‖⟪(u j : EuclideanSpace ℂ n), (T ∘ₗ P).adjoint (b i)⟫_ℂ‖ ^ 2 := fun j => by
      rw [← inner_conj_symm, norm_conj, ← LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
        hconj j]
    simp_rw [hrew1, hrew2, hsum]
    exact hle
  -- Compute trace identity on `u` vs `basisFun n ℂ`
  rw [LinearMap.trace_eq_sum_inner _ u, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun n ℂ)]
    at htr
  have hlhs :
      (∑ i, ⟪u i, ((U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)) ∘ₗ U.subtype) (u i)⟫_ℂ).re =
        (Module.finrank ℂ U : ℝ) - ∑ i, ‖P (u i)‖ ^ 2 := by
    rw [Complex.re_sum]
    have hterm : ∀ i,
        (⟪u i, ((U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)) ∘ₗ U.subtype) (u i)⟫_ℂ).re =
          1 - ‖P (u i)‖ ^ 2 := by
      intro i
      have hproj : ⟪u i, U.orthogonalProjectionOnto ((1 - P.adjoint ∘ₗ P) (u i : EuclideanSpace ℂ n))⟫_ℂ =
          ⟪(u i : EuclideanSpace ℂ n), (1 - P.adjoint ∘ₗ P) (u i : EuclideanSpace ℂ n)⟫_ℂ := by
        generalize (1 - P.adjoint ∘ₗ P) (u i : EuclideanSpace ℂ n) = w
        simp
      change (⟪u i, U.orthogonalProjectionOnto ((1 - P.adjoint ∘ₗ P) (u i : EuclideanSpace ℂ n))⟫_ℂ).re = _
      rw [hproj, LinearMap.sub_apply, Module.End.one_apply, inner_sub_right,
        LinearMap.comp_apply, LinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      have hni : ‖(u i : EuclideanSpace ℂ n)‖ = 1 := u.orthonormal.1 i
      simp [← Complex.ofReal_pow, hni]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hrhs :
      (∑ x, ⟪EuclideanSpace.basisFun n ℂ x,
          (U.subtype ∘ₗ (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
            (EuclideanSpace.basisFun n ℂ x)⟫_ℂ).re ≤ ε := by
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum fun x _ => ?_).trans k
    have h1 : (⟪EuclideanSpace.basisFun n ℂ x,
        (U.subtype ∘ₗ (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
          (EuclideanSpace.basisFun n ℂ x)⟫_ℂ).re ≤
        ‖⟪EuclideanSpace.basisFun n ℂ x,
          (U.subtype ∘ₗ (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
            (EuclideanSpace.basisFun n ℂ x)⟫_ℂ‖ := Complex.re_le_norm _
    have h2 : ‖⟪EuclideanSpace.basisFun n ℂ x,
        (U.subtype ∘ₗ (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
          (EuclideanSpace.basisFun n ℂ x)⟫_ℂ‖ ≤
        ‖(U.subtype ∘ₗ (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
          (EuclideanSpace.basisFun n ℂ x)‖ := by
      calc _ ≤ ‖EuclideanSpace.basisFun n ℂ x‖ *
              ‖(U.subtype ∘ₗ (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
                (EuclideanSpace.basisFun n ℂ x)‖ := norm_inner_le_norm _ _
        _ = _ := by rw [(EuclideanSpace.basisFun n ℂ).orthonormal.1 x, one_mul]
    have h3 : ‖(U.subtype ∘ₗ (U.orthogonalProjectionOnto ∘ₗ (1 - P.adjoint ∘ₗ P)))
          (EuclideanSpace.basisFun n ℂ x)‖ ≤
        ‖(1 - P.adjoint ∘ₗ P) (EuclideanSpace.basisFun n ℂ x)‖ :=
      U.norm_starProjection_apply_le ((1 - P.adjoint ∘ₗ P) (EuclideanSpace.basisFun n ℂ x))
    have h4 : ‖(1 - P.adjoint ∘ₗ P) (EuclideanSpace.basisFun n ℂ x)‖ =
        ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)‖ := by
      rw [EuclideanSpace.basisFun_apply, LinearMap.sub_apply, LinearMap.sub_apply, norm_sub_rev]
    exact h1.trans (h2.trans (h3.trans_eq h4))
  -- Split `‖P (u j)‖² = ‖A.starProjection (P (u j))‖² + ‖Aᗮ.starProjection (P (u j))‖²`
  have hsplit : ∑ j, ‖P (u j)‖ ^ 2 ≤
      ∑ j, ‖A.starProjection (P (u j))‖ ^ 2 + ∑ j, ‖R (P (u j))‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpyth : ‖P (u j)‖ ^ 2 =
        ‖A.starProjection (P (u j))‖ ^ 2 + ‖Aᗮ.starProjection (P (u j))‖ ^ 2 :=
      Submodule.norm_sq_eq_add_norm_sq_projection (P (u j)) A
    rw [hpyth]
    gcongr
    have hmem : P (u j) - R (P (u j)) ∈ A := h (u j) (u j).2
    have hker : Aᗮ.starProjection (P (u j)) = Aᗮ.starProjection (R (P (u j))) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.starProjection_apply_eq_zero_iff Aᗮ).mpr
        (by simpa [Submodule.orthogonal_orthogonal] using hmem)
    rw [hker]
    exact Aᗮ.norm_starProjection_apply_le (R (P (u j)))
  have hdyad :
      (⟪gearDyadSum b (fun x => P (EuclideanSpace.single x 1)),
         gearDyadSum b (fun x => (stdOrthonormalBasis ℂ A x : H))⟫_ℂ).re =
        ∑ x, ‖A.starProjection (P (EuclideanSpace.basisFun n ℂ x))‖ ^ 2 := by
    rw [inner_gearDyadSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    simpa [← Complex.ofReal_pow, EuclideanSpace.basisFun_apply] using
      hAproj (P (EuclideanSpace.single x 1))
  have hB1 : ∑ j, ‖A.starProjection (P (u j))‖ ^ 2 ≤
      ∑ i, ‖A.starProjection (P (EuclideanSpace.basisFun n ℂ i))‖ ^ 2 :=
    hB A.starProjection.toLinearMap
  have hB2 := hB R
  have hRsingle : ∀ x, ‖R (P (EuclideanSpace.basisFun n ℂ x))‖ ^ 2 =
      ‖R (P (EuclideanSpace.single x 1))‖ ^ 2 := fun x => by
    rw [EuclideanSpace.basisFun_apply]
  simp_rw [hRsingle] at hB2
  rw [hdyad]
  have htrace_eq : (Module.finrank ℂ U : ℝ) - ∑ i, ‖P (u i)‖ ^ 2 ≤ ε := by
    rw [← hlhs, htr]; exact hrhs
  linarith

/-- Group-averaged dyadic Gram variance-to-spread theorem:
combines `gearFinrank_sub_le_re_inner_dyadSum`, `gearInner_sum_sum_eq_card_mul`,
Cauchy–Schwarz, AM–GM, and pigeonhole to produce a translate `s : G` whose pullback
dimension satisfies `dim (U s) - ε - ∑_i ‖R (P s e_i)‖² ≤ (x + y) / 2`. -/
theorem gearExists_translate_spread_of_dyadSum
    {G H m n : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Fintype m] [Fintype n] [DecidableEq n] (b : OrthonormalBasis m ℂ H)
    (P : G → (EuclideanSpace ℂ n →ₗ[ℂ] H)) (R : Module.End ℂ H)
    (U : G → Submodule ℂ (EuclideanSpace ℂ n)) (A : Submodule ℂ H)
    {ε M x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hnear : ∀ s, ∑ i, ‖((P s).adjoint ∘ₗ P s - 1) (EuclideanSpace.single i 1)‖ ≤ ε)
    (hmap : ∀ s, ∀ v ∈ U s, P s v - R (P s v) ∈ A)
    {E : G → ℝ}
    (hGram : ∀ a c : G,
      ⟪gearDyadSum b (fun i => P a (EuclideanSpace.single i 1)),
       gearDyadSum b (fun i => P c (EuclideanSpace.single i 1))⟫_ℂ = (E (a⁻¹ * c) : ℂ))
    (hsumE : ∑ s : G, E s ≤ M)
    (hbound : M * (Module.finrank ℂ A : ℝ) ≤ (Fintype.card G : ℝ) * x * y) :
    ∃ s : G, (Module.finrank ℂ (U s) : ℝ) - ε -
      ∑ i, ‖R (P s (EuclideanSpace.single i 1))‖ ^ 2 ≤ (x + y) / 2 := by
  classical
  let wA := gearDyadSum b (fun j => (stdOrthonormalBasis ℂ A j : H))
  let vP (s : G) := gearDyadSum b (fun i => P s (EuclideanSpace.single i 1))
  have hsum_le :
      ∑ s : G, ((Module.finrank ℂ (U s) : ℝ) - ε -
          ∑ i, ‖R (P s (EuclideanSpace.single i 1))‖ ^ 2) ≤
        (⟪∑ s : G, vP s, wA⟫_ℂ).re := by
    calc _ ≤ ∑ s : G, (⟪vP s, wA⟫_ℂ).re :=
            Finset.sum_le_sum fun s _ =>
              gearFinrank_sub_le_re_inner_dyadSum b (P s) R (U s) A (hnear s) (hmap s)
      _ = (∑ s : G, ⟪vP s, wA⟫_ℂ).re := (Complex.re_sum _ _).symm
      _ = (⟪∑ s : G, vP s, wA⟫_ℂ).re := by rw [sum_inner]
  have hnorm_vP : ‖∑ s : G, vP s‖ ^ 2 = (Fintype.card G : ℝ) * ∑ s : G, E s := by
    have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (∑ s : G, vP s)
    rw [h1, gearInner_sum_sum_eq_card_mul (fun s => (E s : ℂ)) hGram]
    simp [← Complex.ofReal_sum]
  have hnorm_wA : ‖wA‖ ^ 2 = (Module.finrank ℂ A : ℝ) := by
    have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) wA
    rw [h1, inner_gearDyadSum]
    have horth : ∀ i j : Fin (Module.finrank ℂ A),
        ‖⟪(stdOrthonormalBasis ℂ A j : H), (stdOrthonormalBasis ℂ A i : H)⟫_ℂ‖ ^ 2 =
          if i = j then (1 : ℝ) else 0 := by
      intro i j
      have hinner : ⟪(stdOrthonormalBasis ℂ A j : H), (stdOrthonormalBasis ℂ A i : H)⟫_ℂ =
          ⟪stdOrthonormalBasis ℂ A j, stdOrthonormalBasis ℂ A i⟫_ℂ := rfl
      rw [hinner, orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ A).orthonormal j i]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    simp only [RCLike.re_to_complex, Complex.re_sum, ← Complex.ofReal_pow,
      Complex.ofReal_re, horth]
    simp
  have hcs : (⟪∑ s : G, vP s, wA⟫_ℂ).re ≤ (Fintype.card G : ℝ) * ((x + y) / 2) := by
    have h0 : 0 ≤ (Fintype.card G : ℝ) * ((x + y) / 2) := by positivity
    by_cases hre : (⟪∑ s : G, vP s, wA⟫_ℂ).re ≤ 0
    · exact hre.trans h0
    · push Not at hre
      have hsq : ((⟪∑ s : G, vP s, wA⟫_ℂ).re) ^ 2 ≤
          ((Fintype.card G : ℝ) * ((x + y) / 2)) ^ 2 := by
        calc ((⟪∑ s : G, vP s, wA⟫_ℂ).re) ^ 2
            ≤ ‖⟪∑ s : G, vP s, wA⟫_ℂ‖ ^ 2 := by
              exact pow_le_pow_left₀ hre.le (Complex.re_le_norm _) 2
          _ ≤ (‖∑ s : G, vP s‖ * ‖wA‖) ^ 2 := by
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
          _ = ‖∑ s : G, vP s‖ ^ 2 * ‖wA‖ ^ 2 := mul_pow _ _ 2
          _ = ((Fintype.card G : ℝ) * ∑ s : G, E s) * (Module.finrank ℂ A : ℝ) := by
              rw [hnorm_vP, hnorm_wA]
          _ ≤ ((Fintype.card G : ℝ) * M) * (Module.finrank ℂ A : ℝ) := by
              gcongr
          _ = (Fintype.card G : ℝ) * (M * (Module.finrank ℂ A : ℝ)) := by ring
          _ ≤ (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * x * y) := by
              gcongr
          _ ≤ ((Fintype.card G : ℝ) * ((x + y) / 2)) ^ 2 := by
              have hamgm : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
              have hG2 : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := sq_nonneg _
              nlinarith
      nlinarith
  have htot : ∑ s : G, ((Module.finrank ℂ (U s) : ℝ) - ε -
      ∑ i, ‖R (P s (EuclideanSpace.single i 1))‖ ^ 2) ≤
      ∑ _s : G, ((x + y) / 2) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le.trans hcs
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  exact ⟨s, hs⟩

/-- Spread condition for a family of linear maps `B : S → V →ₗ[ℂ] W`:
for every subspace `F ≤ W` of share `φ = dim F / dim W`, some `s` has
`dim (B s)⁻¹ F ≤ ((1 + φ) / 2 + η) * dim V`. -/
def GearIsSpread {V W S : Type*} [AddCommGroup V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (B : S → V →ₗ[ℂ] W) (η : ℝ) : Prop :=
  ∀ F : Submodule ℂ W, let φ : ℝ := Module.finrank ℂ F / Module.finrank ℂ W
  ∃ s, (Module.finrank ℂ (F.comap (B s)) : ℝ) ≤ ((1 + φ) / 2 + η) * Module.finrank ℂ V

/-- Wolsey logarithmic greedy covering lemma (`Gear.GramSchur.gearExists_few_translates`):
if `η > 0`, `V ≠ 0`, and `B` is `η`-spread, then a finite subset `t` satisfies
`#t * dim V ≤ 5 * dim W * log (1 + η⁻¹)` and `(1 - 4η) * dim W ≤ dim (⨆ s ∈ t, range (B s))`. -/
theorem gearExists_few_translates {Θ V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W] [Nontrivial V]
    {B : Θ → V →ₗ[ℂ] W} {η : ℝ} (hη : 0 < η) (h : GearIsSpread B η) :
    ∃ t : Finset Θ,
      (#t : ℝ) * Module.finrank ℂ V ≤ 5 * Module.finrank ℂ W * Real.log (1 + η⁻¹) ∧
      (1 - 4 * η) * Module.finrank ℂ W ≤ Module.finrank ℂ ↥(⨆ s ∈ t, (B s).range) := by
  classical
  let T (t : Finset Θ) : Submodule ℂ W := ⨆ s ∈ t, (B s).range
  let ψ (F : Submodule ℂ W) : ℝ :=
    5 * Module.finrank ℂ W * Real.log (1 + (Module.finrank ℂ (W ⧸ F) : ℝ) / Module.finrank ℂ W / η)
  let bound : ℝ := 5 * Module.finrank ℂ W * Real.log (1 + η⁻¹)
  let P (d : ℕ) : Prop :=
    ∃ t : Finset Θ, (#t : ℝ) * Module.finrank ℂ V + ψ (T t) ≤ bound ∧ Module.finrank ℂ (T t) = d
  have hP0 : P (Module.finrank ℂ (T ∅)) := by
    refine ⟨∅, ?_, rfl⟩
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add, ψ, bound]
    gcongr
    have hq : (Module.finrank ℂ (W ⧸ T ∅) : ℝ) / Module.finrank ℂ W ≤ 1 := by
      by_cases hW : (Module.finrank ℂ W : ℝ) = 0
      · simp [hW]
      · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hW))]
        exact_mod_cast Submodule.finrank_quotient_le (T ∅)
    calc (Module.finrank ℂ (W ⧸ T ∅) : ℝ) / Module.finrank ℂ W / η
        ≤ 1 / η := div_le_div_of_nonneg_right hq hη.le
      _ = η⁻¹ := one_div η
  have hle0 : Module.finrank ℂ (T ∅) ≤ Module.finrank ℂ W := Submodule.finrank_le (T ∅)
  let dmax := Nat.findGreatest P (Module.finrank ℂ W)
  have hdmax : P dmax := Nat.findGreatest_spec hle0 hP0
  rcases hdmax with ⟨t, ht, htd⟩
  refine ⟨t, ?_, ?_⟩
  · have hψ0 : 0 ≤ ψ (T t) := by
      dsimp only [ψ]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      have : 0 ≤ (Module.finrank ℂ (W ⧸ T t) : ℝ) / Module.finrank ℂ W / η := by positivity
      linarith
    linarith
  · by_contra hlt
    push Not at hlt
    by_cases hW0 : Module.finrank ℂ W = 0
    · simp [hW0] at hlt
      have : (0 : ℝ) ≤ (Module.finrank ℂ ↥(⨆ s ∈ t, (B s).range) : ℝ) := Nat.cast_nonneg _
      linarith
    have hWpos : (0 : ℝ) < Module.finrank ℂ W := by exact_mod_cast Nat.pos_of_ne_zero hW0
    have hVpos : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast Module.finrank_pos (R := ℂ) (M := V)
    obtain ⟨s, hs⟩ := h (T t)
    have hqadd : Module.finrank ℂ (W ⧸ T t) + Module.finrank ℂ (T t) = Module.finrank ℂ W :=
      Submodule.finrank_quotient_add_finrank (T t)
    have hqaddR : (Module.finrank ℂ (W ⧸ T t) : ℝ) + Module.finrank ℂ (T t) = Module.finrank ℂ W := by
      exact_mod_cast hqadd
    -- Compute dimension jump when adjoining `range (B s)` to `T t`
    let f : V →ₗ[ℂ] W ⧸ T t := (T t).mkQ ∘ₗ B s
    have hker : LinearMap.ker f = (T t).comap (B s) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have hrk : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
        Module.finrank ℂ V := LinearMap.finrank_range_add_finrank_ker f
    have hker_le : (Module.finrank ℂ (LinearMap.ker f) : ℝ) ≤
        ((1 + (Module.finrank ℂ (T t) : ℝ) / Module.finrank ℂ W) / 2 + η) * Module.finrank ℂ V := by
      rw [hker]; exact hs
    have hTins : T (insert s t) = T t ⊔ (B s).range := by
      simp [T, Finset.iSup_insert, sup_comm]
    have hquot_drop :
        Module.finrank ℂ (W ⧸ T t) =
          Module.finrank ℂ (W ⧸ (T t ⊔ (B s).range)) + Module.finrank ℂ (LinearMap.range f) := by
      have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
      have hrange : LinearMap.range f = Submodule.map (T t).mkQ (B s).range := by
        rw [LinearMap.range_comp]
      have heq1 : Module.finrank ℂ ((W ⧸ T t) ⧸ LinearMap.range f) =
          Module.finrank ℂ (W ⧸ (T t ⊔ (B s).range)) := by
        rw [hrange]
        exact (Submodule.quotientQuotientEquivQuotientSup (T t) (B s).range).finrank_eq
      linarith
    have hqnew_add : Module.finrank ℂ (W ⧸ (T t ⊔ (B s).range)) +
        Module.finrank ℂ ↥(T t ⊔ (B s).range) = Module.finrank ℂ W :=
      Submodule.finrank_quotient_add_finrank (T t ⊔ (B s).range)
    have hgain_eq : (Module.finrank ℂ (LinearMap.range f) : ℝ) =
        (Module.finrank ℂ ↥(T t ⊔ (B s).range) : ℝ) - Module.finrank ℂ (T t) := by
      have : Module.finrank ℂ ↥(T t ⊔ (B s).range) =
          Module.finrank ℂ (T t) + Module.finrank ℂ (LinearMap.range f) := by omega
      have hcast : (Module.finrank ℂ ↥(T t ⊔ (B s).range) : ℝ) =
          (Module.finrank ℂ (T t) : ℝ) + Module.finrank ℂ (LinearMap.range f) := by
        exact_mod_cast this
      linarith
    have hgain_lb :
        ((1 - (Module.finrank ℂ (T t) : ℝ) / Module.finrank ℂ W) / 2 - η) * Module.finrank ℂ V ≤
          Module.finrank ℂ (LinearMap.range f) := by
      have hrkR : (Module.finrank ℂ (LinearMap.range f) : ℝ) + Module.finrank ℂ (LinearMap.ker f) =
          Module.finrank ℂ V := by exact_mod_cast hrk
      linarith
    -- Show `4 * η < q / dim W` where `q = dim (W ⧸ T t)`
    have hq_big : 4 * η * Module.finrank ℂ W < (Module.finrank ℂ (W ⧸ T t) : ℝ) := by linarith
    have hgain_pos : 0 < (Module.finrank ℂ (LinearMap.range f) : ℝ) := by
      have hfrac : 4 * η < 1 - (Module.finrank ℂ (T t) : ℝ) / Module.finrank ℂ W := by
        have : 1 - (Module.finrank ℂ (T t) : ℝ) / Module.finrank ℂ W =
            (Module.finrank ℂ (W ⧸ T t) : ℝ) / Module.finrank ℂ W := by
          field_simp [hWpos.ne']; linarith
        rw [this, lt_div_iff₀ hWpos]; exact hq_big
      have hpos1 : 0 < ((1 - (Module.finrank ℂ (T t) : ℝ) / Module.finrank ℂ W) / 2 - η) *
          Module.finrank ℂ V := mul_pos (by linarith) hVpos
      linarith
    have hψ_drop : ψ (T t ⊔ (B s).range) - ψ (T t) ≤ -(Module.finrank ℂ V : ℝ) := by
      dsimp only [ψ]
      set q1 : ℝ := (Module.finrank ℂ (W ⧸ (T t ⊔ (B s).range)) : ℝ)
      set q0 : ℝ := (Module.finrank ℂ (W ⧸ T t) : ℝ)
      set Wd : ℝ := (Module.finrank ℂ W : ℝ)
      set Δ : ℝ := (Module.finrank ℂ (LinearMap.range f) : ℝ)
      have hqrel : q1 + Δ = q0 := by
        dsimp only [q1, Δ, q0]
        exact_mod_cast hquot_drop.symm
      have h1 : 0 < 1 + q1 / Wd / η := by positivity
      have h2 : 0 < 1 + q0 / Wd / η := by positivity
      rw [← mul_sub, ← Real.log_div h1.ne' h2.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      have hnum : (1 + q1 / Wd / η) / (1 + q0 / Wd / η) - 1 =
          -(Δ / (Wd * η + q0)) := by
        have hden : 1 + q0 / Wd / η = (Wd * η + q0) / (Wd * η) := by
          field_simp [hWpos.ne', hη.ne']
        have hnum' : 1 + q1 / Wd / η = (Wd * η + q1) / (Wd * η) := by
          field_simp [hWpos.ne', hη.ne']
        rw [hnum', hden, div_div_div_cancel_right₀ (mul_pos hWpos hη).ne']
        have hposden : 0 < Wd * η + q0 := by positivity
        field_simp [hposden.ne']
        linarith
      have hstep : 5 * Wd * Real.log ((1 + q1 / Wd / η) / (1 + q0 / Wd / η)) ≤
          5 * Wd * (-(Δ / (Wd * η + q0))) := by
        rw [← hnum]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      refine hstep.trans ?_
      have hposden : 0 < Wd * η + q0 := by positivity
      have hΔ_lb : (q0 / (2 * Wd) - η) * Module.finrank ℂ V ≤ Δ := by
        have : 1 - (Module.finrank ℂ (T t) : ℝ) / Wd = q0 / Wd := by
          field_simp [hWpos.ne']; linarith
        have h' : (q0 / Wd / 2 - η) * Module.finrank ℂ V ≤ Δ := by
          rw [← this]; exact hgain_lb
        have heq : q0 / Wd / 2 = q0 / (2 * Wd) := by ring
        rwa [← heq]
      -- Goal: `5 * Wd * -(Δ / (Wd * η + q0)) ≤ -dim V`, i.e., `dim V * (Wd * η + q0) ≤ 5 * Wd * Δ`
      have hkey : (Module.finrank ℂ V : ℝ) * (Wd * η + q0) ≤ 5 * Wd * Δ := by
        have h5 : 5 * Wd * ((q0 / (2 * Wd) - η) * Module.finrank ℂ V) ≤ 5 * Wd * Δ :=
          mul_le_mul_of_nonneg_left hΔ_lb (by positivity)
        have h5' : 5 * Wd * ((q0 / (2 * Wd) - η) * Module.finrank ℂ V) =
            (Module.finrank ℂ V : ℝ) * (5 / 2 * q0 - 5 * Wd * η) := by
          field_simp [hWpos.ne']
        rw [h5'] at h5
        have h6 : Wd * η + q0 ≤ 5 / 2 * q0 - 5 * Wd * η := by linarith
        have h7 : (Module.finrank ℂ V : ℝ) * (Wd * η + q0) ≤
            (Module.finrank ℂ V : ℝ) * (5 / 2 * q0 - 5 * Wd * η) :=
          mul_le_mul_of_nonneg_left h6 hVpos.le
        linarith
      rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ hposden]
      linarith
    -- Now `insert s t` satisfies `P (finrank (T (insert s t)))` with strictly larger finrank!
    have hP_ins : P (Module.finrank ℂ (T (insert s t))) := by
      refine ⟨insert s t, ?_, rfl⟩
      have hcard : (#(insert s t) : ℝ) ≤ (#t : ℝ) + 1 := by
        exact_mod_cast Finset.card_insert_le s t
      rw [hTins]
      nlinarith
    have hgt : dmax < Module.finrank ℂ (T (insert s t)) := by
      rw [← htd, hTins]
      have : (Module.finrank ℂ (T t) : ℝ) < Module.finrank ℂ ↥(T t ⊔ (B s).range) := by linarith
      exact_mod_cast this
    have hle_max := Nat.le_findGreatest (Submodule.finrank_le (T (insert s t))) hP_ins
    omega

/-- Weighted `L²`-energy Young inequality: for `ε > 0` and nonnegative weights `c i`,
`∑ i ∈ s, ‖a i + b i‖² / c i ≤ (1 + ε) ∑ ‖a i‖² / c i + (1 + ε⁻¹) ∑ ‖b i‖² / c i`. -/
theorem gearWeighted_norm_sq_add_le {α V : Type*} [NormedAddCommGroup V] (s : Finset α)
    (a b : α → V) (c : α → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) {ε : ℝ} (hε : 0 < ε) :
    ∑ i ∈ s, ‖a i + b i‖ ^ 2 / c i ≤
      (1 + ε) * (∑ i ∈ s, ‖a i‖ ^ 2 / c i) + (1 + ε⁻¹) * (∑ i ∈ s, ‖b i‖ ^ 2 / c i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hci : 0 ≤ c i := hc i hi
  have hpt : ‖a i + b i‖ ^ 2 ≤ (1 + ε) * ‖a i‖ ^ 2 + (1 + ε⁻¹) * ‖b i‖ ^ 2 := by
    have htri : ‖a i + b i‖ ≤ ‖a i‖ + ‖b i‖ := norm_add_le (a i) (b i)
    have hsq : ‖a i + b i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hyoung : 2 * ‖a i‖ * ‖b i‖ ≤ ε * ‖a i‖ ^ 2 + ε⁻¹ * ‖b i‖ ^ 2 := by
      have h0 : 0 ≤ (ε * ‖a i‖ - ‖b i‖) ^ 2 := sq_nonneg _
      have h1 : 2 * ε * ‖a i‖ * ‖b i‖ ≤ ε ^ 2 * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
      have hne : ε ≠ 0 := hε.ne'
      have hl : ε⁻¹ * (2 * ε * ‖a i‖ * ‖b i‖) = 2 * ‖a i‖ * ‖b i‖ := by field_simp [hne]
      have hr : ε⁻¹ * (ε ^ 2 * ‖a i‖ ^ 2 + ‖b i‖ ^ 2) = ε * ‖a i‖ ^ 2 + ε⁻¹ * ‖b i‖ ^ 2 := by
        field_simp [hne]
      linarith
    nlinarith
  calc ‖a i + b i‖ ^ 2 / c i
      ≤ ((1 + ε) * ‖a i‖ ^ 2 + (1 + ε⁻¹) * ‖b i‖ ^ 2) / c i :=
        div_le_div_of_nonneg_right hpt hci
    _ = (1 + ε) * (‖a i‖ ^ 2 / c i) + (1 + ε⁻¹) * (‖b i‖ ^ 2 / c i) := by ring

/-- Left-invariant group measure-theoretic Schur test:
if `μ` is left-invariant on `G` and `K y ^ 2 ≤ f y * g (γ⁻¹ * y)` for all `y : G`, then
`(∫⁻ y, K y ∂μ)² ≤ (∫⁻ y, f y ∂μ) * (∫⁻ y, g y ∂μ)`. -/
theorem gearSchur_test_lintegral_sq_le {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {μ : MeasureTheory.Measure G} [μ.IsMulLeftInvariant]
    {K f g : G → ENNReal} (γ : G)
    (hf : AEMeasurable f μ) (hg : AEMeasurable (fun y => g (γ⁻¹ * y)) μ)
    (hK : ∀ y, K y ^ 2 ≤ f y * g (γ⁻¹ * y)) :
    (∫⁻ y, K y ∂μ) ^ 2 ≤ (∫⁻ y, f y ∂μ) * (∫⁻ y, g y ∂μ) := by
  have hshift : ∫⁻ y, g (γ⁻¹ * y) ∂μ = ∫⁻ y, g y ∂μ :=
    MeasureTheory.lintegral_mul_left_eq_self g γ⁻¹
  rw [← hshift]
  have h1 : ∀ y, K y ≤ (f y) ^ ((2 : ℝ)⁻¹) * (g (γ⁻¹ * y)) ^ ((2 : ℝ)⁻¹) := fun y => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have h2 : (K y) ^ (2 : ℝ) ≤ f y * g (γ⁻¹ * y) := by
      simpa [ENNReal.rpow_two] using hK y
    exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).mpr h2
  have hint : ∫⁻ y, K y ∂μ ≤
      (∫⁻ y, f y ∂μ) ^ ((2 : ℝ)⁻¹) * (∫⁻ y, g (γ⁻¹ * y) ∂μ) ^ ((2 : ℝ)⁻¹) := by
    calc ∫⁻ y, K y ∂μ
        ≤ ∫⁻ y, (f y) ^ ((2 : ℝ)⁻¹) * (g (γ⁻¹ * y)) ^ ((2 : ℝ)⁻¹) ∂μ :=
          MeasureTheory.lintegral_mono h1
      _ ≤ (∫⁻ y, ((f y) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) *
            (∫⁻ y, ((g (γ⁻¹ * y)) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) := by
          simpa [one_div] using
            ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
              (hf.pow_const _) (hg.pow_const _)
      _ = (∫⁻ y, f y ∂μ) ^ ((2 : ℝ)⁻¹) * (∫⁻ y, g (γ⁻¹ * y) ∂μ) ^ ((2 : ℝ)⁻¹) := by
          simp_rw [← ENNReal.rpow_mul]
          norm_num
  have hsq : (∫⁻ y, K y ∂μ) ^ (2 : ℝ) ≤
      ((∫⁻ y, f y ∂μ) ^ ((2 : ℝ)⁻¹) * (∫⁻ y, g (γ⁻¹ * y) ∂μ) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow hint (by positivity)
  rw [ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  simpa using hsq

end Gear.GramSchur
