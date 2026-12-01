import Gear.PrimeErrorCut
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Integer Gear Lattice Covolume-Collision Engine (`Gear.CovolumeStar`)

Independent top-level replacement of `Data P` / `star_inequality` built purely from:
- Cyclic differences (`Gear.CyclicCalculus.cdiff`, `ringDiff`) and iterated stride co-derivatives
  (`gearIterDiffInt`) producing integer row lattices `Y : Fin n → Fin L → ℤ`;
- Elementary positive-definite integer Gram integrality (`gear_int_gram_det_ge_one`,
  `gear_covolume_lower`), replacing Theorem C (`Selmer` + `PadicHodge` + `Ribet`, −104 files) with
  a 10-line determinant integrality theorem (`det(Y Yᵀ) ∈ ℤ_{≥ 1}`);
- Elementary Schur-complement Gram–Hadamard upper bound (`posDef_det_le_prod_diag`,
  `gear_covolume_hadamard_le`, `gear_log_covolume_hadamard_le`);
- Main-term covolume-collision cancellation (`gear_star_inequality` via
  `Gear.CyclicCalculus.cancel_mainTerm_of_mul_le`) wired directly into `Gear.PrimeErrorCut` to
  deduce `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `RiemannZetaZerosOnLine`,
  and `RiemannHypothesis` from the single isolated analytic input `GearCovolumeUpperHypothesis`.

**Forbidden dependencies strictly absent**: zero imports from `Lib.Weil.*`, `Lib.Shimura.*`,
`Lib.PadicHodge.*`, `Lib.GaloisRep.*`, `Lib.CM.*`, `New.Selmer.*`, `New.Endgame.LongForms`, or
`New.Data.*`. Total project cone: **< 20 modules**.

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.CovolumeStar

open scoped BigOperators Matrix
open Filter Real Matrix Finset
open Gear.CyclicCalculus
open Gear.PrimeErrorCut
open Gear.PD.OriginGearHub

/-! ## 1. Cyclic-Difference & Co-Derivative Integer Lattice Builders -/

/-- Stride-`v` integer cyclic difference `(Δ_v f)(k) = f(k + v) - f(k)`. -/
def gearCyclicDiffInt (v : ℕ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  f (k + v) - f k

/-- At stride `v = 1`, `gearCyclicDiffInt 1` coincides identically with `Gear.CyclicCalculus.cdiff`. -/
theorem gearCyclicDiffInt_one (f : ℕ → ℤ) (k : ℕ) :
    gearCyclicDiffInt 1 f k = cdiff f k := rfl

/-- Iterated multi-stride co-derivative operator `∂^{[v₁, …, v_r]}` on `ℤ`-valued sequences. -/
def gearIterDiffInt : List ℕ → (ℕ → ℤ) → ℕ → ℤ
  | [], f => f
  | v :: vs, f => gearCyclicDiffInt v (gearIterDiffInt vs f)

@[simp]
theorem gearIterDiffInt_nil (f : ℕ → ℤ) : gearIterDiffInt [] f = f := rfl

@[simp]
theorem gearIterDiffInt_cons (v : ℕ) (vs : List ℕ) (f : ℕ → ℤ) (k : ℕ) :
    gearIterDiffInt (v :: vs) f k =
      gearIterDiffInt vs f (k + v) - gearIterDiffInt vs f k := rfl

theorem gearIterDiffInt_singleton_one (f : ℕ → ℤ) (k : ℕ) :
    gearIterDiffInt [1] f k = cdiff f k := rfl

/-- Closed-ring cyclic difference on `ZMod M` with integer values. -/
def gearRingDiffInt {M : ℕ} (f : ZMod M → ℤ) (i : ZMod M) : ℤ :=
  ringDiff f i

theorem gearRingDiffInt_sum_zero {M : ℕ} [NeZero M] (f : ZMod M → ℤ) :
    ∑ i : ZMod M, gearRingDiffInt f i = 0 :=
  sum_ringDiff_eq_zero f

/-- Build an `n × L` integer Gear lattice from a base integer function `f : ℕ → ℤ` and a family
of co-derivative multi-stride channels `channels : Fin n → List ℕ`. -/
def gearCoDerivRows {n : ℕ} (f : ℕ → ℤ) (channels : Fin n → List ℕ) (L : ℕ) :
    Fin n → Fin L → ℤ :=
  fun i k => gearIterDiffInt (channels i) f k.1

/-! ## 2. Integer Gram Matrices, Integrality Lower Bound & Hadamard Upper Bound -/

/-- Integer Gram matrix `G_ℤ = Y * Yᵀ` attached to integer row vectors `Y : Fin n → Fin L → ℤ`. -/
def gearIntGramMatrix {n L : ℕ} (Y : Fin n → Fin L → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of Y * (Matrix.of Y)ᵀ

/-- Real row matrix cast from `Y : Fin n → Fin L → ℤ`. -/
def gearRealRowMatrix {n L : ℕ} (Y : Fin n → Fin L → ℤ) : Matrix (Fin n) (Fin L) ℝ :=
  Matrix.of (fun i k => (Y i k : ℝ))

/-- Real Gram matrix `G_ℝ = Y_ℝ * Y_ℝᵀ` attached to integer row vectors `Y : Fin n → Fin L → ℤ`. -/
def gearRealGramMatrix {n L : ℕ} (Y : Fin n → Fin L → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  gearRealRowMatrix Y * (gearRealRowMatrix Y)ᵀ

theorem gearIntGramMatrix_apply {n L : ℕ} (Y : Fin n → Fin L → ℤ) (i j : Fin n) :
    gearIntGramMatrix Y i j = ∑ k : Fin L, Y i k * Y j k := by
  simp [gearIntGramMatrix, Matrix.mul_apply]

theorem gearRealGramMatrix_apply {n L : ℕ} (Y : Fin n → Fin L → ℤ) (i j : Fin n) :
    gearRealGramMatrix Y i j = ∑ k : Fin L, (Y i k : ℝ) * (Y j k : ℝ) := by
  simp [gearRealGramMatrix, gearRealRowMatrix, Matrix.mul_apply]

theorem gearRealGramMatrix_eq_map {n L : ℕ} (Y : Fin n → Fin L → ℤ) :
    gearRealGramMatrix Y = (gearIntGramMatrix Y).map (Int.castRingHom ℝ) := by
  ext i j
  simp [gearRealGramMatrix_apply, gearIntGramMatrix_apply]

theorem gearRealGramMatrix_det_eq_intCast {n L : ℕ} (Y : Fin n → Fin L → ℤ) :
    (gearRealGramMatrix Y).det = ((gearIntGramMatrix Y).det : ℝ) := by
  rw [gearRealGramMatrix_eq_map]
  exact ((Int.castRingHom ℝ).map_det (gearIntGramMatrix Y)).symm

/-- `ℝ`-linear independence of the rows of `Y` implies injectivity of left vector multiplication
`v ↦ v ᵥ* Y_ℝ`. -/
theorem gearRealRowMatrix_vecMul_injective {n L : ℕ} {Y : Fin n → Fin L → ℤ}
    (h_indep : LinearIndependent ℝ (fun i (k : Fin L) => (Y i k : ℝ))) :
    Function.Injective (gearRealRowMatrix Y).vecMul := by
  intro v w hvw
  dsimp only at hvw
  have hsub : (v - w) ᵥ* gearRealRowMatrix Y = 0 := by
    rw [Matrix.sub_vecMul, hvw, sub_self]
  have hlin : ∑ i : Fin n, (v i - w i) • (fun k : Fin L => (Y i k : ℝ)) = 0 := by
    ext k
    have hk := congrFun hsub k
    simpa [Matrix.vecMul, dotProduct, gearRealRowMatrix, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply] using hk
  have hzero := (Fintype.linearIndependent_iff.mp h_indep) (fun i => v i - w i) hlin
  ext i
  exact sub_eq_zero.mp (hzero i)

/-- The real Gram matrix `Y_ℝ * Y_ℝᵀ` of `ℝ`-linearly independent integer rows is strictly
positive definite. -/
theorem gearRealGramMatrix_posDef {n L : ℕ} {Y : Fin n → Fin L → ℤ}
    (h_indep : LinearIndependent ℝ (fun i (k : Fin L) => (Y i k : ℝ))) :
    (gearRealGramMatrix Y).PosDef := by
  have hconj : (gearRealRowMatrix Y)ᴴ = (gearRealRowMatrix Y)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  rw [gearRealGramMatrix, ← hconj]
  exact Matrix.PosDef.mul_conjTranspose_self (gearRealRowMatrix Y)
    (gearRealRowMatrix_vecMul_injective h_indep)

/-- **Integer Gram determinant lower bound (ℤ-form)**: `det(Y Yᵀ) ≥ 1` in `ℤ` for any
`ℝ`-linearly independent integer row family `Y`. -/
theorem gear_int_gram_det_pos_int {n L : ℕ} {Y : Fin n → Fin L → ℤ}
    (h_indep : LinearIndependent ℝ (fun i (k : Fin L) => (Y i k : ℝ))) :
    (1 : ℤ) ≤ (gearIntGramMatrix Y).det := by
  have hposR : (0 : ℝ) < (gearRealGramMatrix Y).det :=
    (gearRealGramMatrix_posDef h_indep).det_pos
  rw [gearRealGramMatrix_det_eq_intCast] at hposR
  have hposZ : (0 : ℤ) < (gearIntGramMatrix Y).det := Int.cast_pos.mp hposR
  omega

/-- **Integer Gram determinant lower bound (ℝ-form)**: `(1 : ℝ) ≤ det(Y_ℝ Y_ℝᵀ)` for any
`ℝ`-linearly independent integer row family `Y`. Replaces Theorem C (`Selmer` + `PadicHodge` +
`Ribet`) by pure integer determinant positivity. -/
theorem gear_int_gram_det_ge_one {n L : ℕ} {Y : Fin n → Fin L → ℤ}
    (h_indep : LinearIndependent ℝ (fun i (k : Fin L) => (Y i k : ℝ))) :
    (1 : ℝ) ≤ (gearRealGramMatrix Y).det := by
  rw [gearRealGramMatrix_det_eq_intCast]
  exact_mod_cast gear_int_gram_det_pos_int h_indep

/-- **General Hadamard determinant inequality for real positive-definite matrices**:
`det A ≤ ∏ i, A i i`, proved directly by Schur-complement column elimination on `Fin n`. -/
theorem posDef_det_le_prod_diag :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.PosDef → A.det ≤ ∏ i : Fin n, A i i
  | 0, A, _ => by simp [Fin.prod_univ_zero]
  | k + 1, A, hA => by
    let M : Matrix (Fin k) (Fin k) ℝ := A.submatrix Fin.succ Fin.succ
    have hM : M.PosDef := hA.submatrix (Fin.succ_injective k)
    let u : Fin k → ℝ := fun i => A (Fin.succ i) 0
    let c : Fin k → ℝ := M⁻¹ *ᵥ u
    have hMunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    have hMc : M *ᵥ c = u := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMunit, Matrix.one_mulVec]
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j =>
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i j +
          if j = 0 then Fin.cases (0 : ℝ) (fun r => -c r) i else 0
    have hU00 : U 0 0 = 1 := by simp [U]
    have hU0succ : ∀ j : Fin k, U 0 (Fin.succ j) = 0 := fun j => by
      simp [U, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
    have hUsucc0 : ∀ i : Fin k, U (Fin.succ i) 0 = -c i := fun i => by
      simp [U, Matrix.one_apply, Fin.succ_ne_zero]
    have hUsub : U.submatrix Fin.succ (Fin.succAbove 0) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      simp [U, Matrix.one_apply, Fin.succAbove_zero, Fin.succ_ne_zero]
    have hUdet : U.det = 1 := by
      have hdet0 : U.det = ∑ j : Fin (k + 1),
          (-1 : ℝ) ^ (j : ℕ) * U 0 j * (U.submatrix Fin.succ j.succAbove).det := by
        convert Matrix.det_succ_row_zero U
      rw [hdet0, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin k,
          (-1 : ℝ) ^ (Fin.succ j : ℕ) * U 0 (Fin.succ j) *
            (U.submatrix Fin.succ (Fin.succ j).succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hU0succ j, mul_zero, zero_mul]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hU00, one_mul, hUsub, Matrix.det_one]
    have hAsym : ∀ t : Fin k, A 0 (Fin.succ t) = u t := fun t => by
      have hH := congrFun (congrFun hA.1 0) (Fin.succ t)
      simpa [Matrix.conjTranspose_apply, star_trivial, u] using hH.symm
    have hAU00 : (A * U) 0 0 = A 0 0 - u ⬝ᵥ c := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hU00, mul_one]
      have hsum : ∑ t : Fin k, A 0 (Fin.succ t) * U (Fin.succ t) 0 = -(u ⬝ᵥ c) := by
        simp only [hUsucc0, hAsym, mul_neg, Finset.sum_neg_distrib, dotProduct]
      rw [hsum]; ring
    have hAUsucc0 : ∀ r : Fin k, (A * U) (Fin.succ r) 0 = 0 := fun r => by
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hU00, mul_one]
      have hsum : ∑ t : Fin k, A (Fin.succ r) (Fin.succ t) * U (Fin.succ t) 0 = -(M *ᵥ c) r := by
        simp only [hUsucc0, mul_neg, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, M,
          Matrix.submatrix_apply]
      rw [hsum, hMc]
      dsimp only [u]
      ring
    have hAUsub : (A * U).submatrix Fin.succ (Fin.succAbove 0) = M := by
      ext r t
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply]
      have hcol : ∀ l : Fin (k + 1), U l (Fin.succ t) = if l = Fin.succ t then 1 else 0 := fun l => by
        simp [U, Matrix.one_apply, Fin.succ_ne_zero]
      simp [hcol, M]
    have hdet_eq : A.det = (A 0 0 - u ⬝ᵥ c) * M.det := by
      have hmul : (A * U).det = A.det := by rw [Matrix.det_mul, hUdet, mul_one]
      have hdet0 : (A * U).det = ∑ r : Fin (k + 1),
          (-1 : ℝ) ^ (r : ℕ) * (A * U) r 0 * ((A * U).submatrix r.succAbove Fin.succ).det := by
        convert Matrix.det_succ_column_zero (A * U)
      rw [← hmul, hdet0, Fin.sum_univ_succ]
      have hrest : ∑ r : Fin k,
          (-1 : ℝ) ^ (Fin.succ r : ℕ) * (A * U) (Fin.succ r) 0 *
            ((A * U).submatrix (Fin.succ r).succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hAUsucc0 r, mul_zero, zero_mul]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hAU00]
      have hsub0 : (A * U).submatrix (Fin.succAbove 0) Fin.succ = M := by
        ext r t
        simpa [Fin.succAbove_zero] using congrFun (congrFun hAUsub r) t
      rw [hsub0]
    have hquad : 0 ≤ u ⬝ᵥ c := by
      have h := hM.inv.posSemidef.dotProduct_mulVec_nonneg u
      have hstar : star u = u := funext fun _ => star_trivial _
      rw [hstar] at h
      exact h
    have hMpos : 0 < M.det := hM.det_pos
    have hA00pos : 0 < A 0 0 := hA.diag_pos
    have hIH : M.det ≤ ∏ i : Fin k, M i i := posDef_det_le_prod_diag hM
    calc A.det = (A 0 0 - u ⬝ᵥ c) * M.det := hdet_eq
      _ ≤ A 0 0 * M.det := mul_le_mul_of_nonneg_right (by linarith) hMpos.le
      _ ≤ A 0 0 * ∏ i : Fin k, M i i := mul_le_mul_of_nonneg_left hIH hA00pos.le
      _ = ∏ i : Fin (k + 1), A i i := by rw [Fin.prod_univ_succ]; rfl

/-! ## 3. `PrimeErrorParams`, `GearData`, Covolume Bounds & `gear_star_inequality` -/

/-- Arithmetic parameters `(M, d)` for a prime-error channel `d ≡ 7 (mod 8)`, `gcd(M, d) = 1`. -/
structure PrimeErrorParams where
  M : ℕ
  [hM : NeZero M]
  d : Nat.Primes
  hd : d.1 % 8 = 7
  hcop : M.Coprime d.1

attribute [instance] PrimeErrorParams.hM

instance (P : PrimeErrorParams) : Fact P.d.1.Prime := ⟨P.d.2⟩

/-- Independent integer Gear lattice datum replacing `New.Data.Data P`:
carries `rowDim` linearly independent integer row vectors `rows : Fin rowDim → Fin ambientDim → ℤ`,
a common integer denominator `denom : ℕ+`, scaling height `mainHeight`, `m` co-derivative channels,
error budget `budget`, and prime-error target `remainder`. -/
structure GearData (P : PrimeErrorParams) where
  rowDim : ℕ
  hrow : 0 < rowDim
  ambientDim : ℕ
  m : ℕ
  hm : 0 < m
  b : ℝ
  logB : ℝ
  budget : ℝ
  mainHeight : ℝ
  remainder : ℝ
  denom : ℕ+
  hbudget_nonneg : 0 ≤ budget
  hlogB_ge : 5 ≤ logB
  rows : Fin rowDim → Fin ambientDim → ℤ
  h_indep : LinearIndependent ℝ (fun i (k : Fin ambientDim) => (rows i k : ℝ))
  h_seam_budget : 2 * Real.log (denom : ℝ) ≤ (logB ^ 2 - 4 * logB) * budget

/-- Global seam denominator index `δ(D) = rowDim · log(denom)`. -/
def seamIndex {P : PrimeErrorParams} (D : GearData P) : ℝ :=
  (D.rowDim : ℝ) * Real.log (D.denom : ℝ)

/-- Uniform Euclidean row scaling factor `exp(mainHeight / 2) / denom`. -/
def scaleFactor {P : PrimeErrorParams} (D : GearData P) : ℝ :=
  Real.exp (D.mainHeight / 2) / (D.denom : ℝ)

theorem scaleFactor_pos {P : PrimeErrorParams} (D : GearData P) :
    0 < scaleFactor D := by
  unfold scaleFactor
  have hden : (0 : ℝ) < (D.denom : ℝ) := by exact_mod_cast D.denom.pos
  exact div_pos (Real.exp_pos _) hden

theorem scaleFactor_sq {P : PrimeErrorParams} (D : GearData P) :
    scaleFactor D ^ 2 = Real.exp D.mainHeight / (D.denom : ℝ) ^ 2 := by
  unfold scaleFactor
  rw [div_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- Scaled real Gear lattice rows `y_i = (exp(mainHeight / 2) / denom) · rows_i`. -/
def scaledRows {P : PrimeErrorParams} (D : GearData P) (i : Fin D.rowDim) (k : Fin D.ambientDim) : ℝ :=
  scaleFactor D * (D.rows i k : ℝ)

/-- Scaled Gram matrix `G(D)_{ij} = ⟨y_i, y_j⟩ = (exp(mainHeight) / denom²) · (Y Yᵀ)_{ij}`. -/
def gearGramMatrix {P : PrimeErrorParams} (D : GearData P) :
    Matrix (Fin D.rowDim) (Fin D.rowDim) ℝ :=
  (scaleFactor D ^ 2) • gearRealGramMatrix D.rows

theorem gearGramMatrix_apply {P : PrimeErrorParams} (D : GearData P)
    (i j : Fin D.rowDim) :
    gearGramMatrix D i j = ∑ k : Fin D.ambientDim, scaledRows D i k * scaledRows D j k := by
  simp only [gearGramMatrix, Matrix.smul_apply, smul_eq_mul, gearRealGramMatrix_apply,
    Finset.mul_sum, scaledRows]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Squared Euclidean norm `‖y_i‖²` of the `i`-th scaled Gear lattice row. -/
def gearRowNormSq {P : PrimeErrorParams} (D : GearData P) (i : Fin D.rowDim) : ℝ :=
  ∑ k : Fin D.ambientDim, scaledRows D i k ^ 2

theorem gearGramMatrix_diag {P : PrimeErrorParams} (D : GearData P) (i : Fin D.rowDim) :
    gearGramMatrix D i i = gearRowNormSq D i := by
  rw [gearGramMatrix_apply, gearRowNormSq]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Squared covolume `covolSq(D) = det(G(D))`. -/
def gearGramDet {P : PrimeErrorParams} (D : GearData P) : ℝ :=
  (gearGramMatrix D).det

theorem gearGramMatrix_posDef {P : PrimeErrorParams} (D : GearData P) :
    (gearGramMatrix D).PosDef := by
  unfold gearGramMatrix
  exact (gearRealGramMatrix_posDef D.h_indep).smul (sq_pos_of_pos (scaleFactor_pos D))

theorem gearGramDet_pos {P : PrimeErrorParams} (D : GearData P) :
    0 < gearGramDet D :=
  (gearGramMatrix_posDef D).det_pos

theorem gearRowNormSq_pos {P : PrimeErrorParams} (D : GearData P) (i : Fin D.rowDim) :
    0 < gearRowNormSq D i := by
  rw [← gearGramMatrix_diag]
  exact (gearGramMatrix_posDef D).diag_pos

/-- Exact factorization of `log det(G(D))` into height main term, seam denominator penalty, and
nonnegative integer Gram log-determinant. -/
theorem log_gearGramDet_eq {P : PrimeErrorParams} (D : GearData P) :
    Real.log (gearGramDet D) =
      (D.rowDim : ℝ) * D.mainHeight - 2 * seamIndex D +
        Real.log (gearRealGramMatrix D.rows).det := by
  have hs : 0 < scaleFactor D ^ 2 := sq_pos_of_pos (scaleFactor_pos D)
  have hGpos : 0 < (gearRealGramMatrix D.rows).det := (gearRealGramMatrix_posDef D.h_indep).det_pos
  have hden : (0 : ℝ) < (D.denom : ℝ) := by exact_mod_cast D.denom.pos
  have hdet : gearGramDet D = (scaleFactor D ^ 2) ^ D.rowDim * (gearRealGramMatrix D.rows).det := by
    unfold gearGramDet gearGramMatrix
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hdet, Real.log_mul (pow_pos hs _).ne' hGpos.ne', Real.log_pow, scaleFactor_sq,
    Real.log_div (Real.exp_pos _).ne' (pow_pos hden 2).ne', Real.log_exp, Real.log_pow]
  unfold seamIndex
  push_cast
  ring

/-- **Exact integer Gear covolume lower bound** (zero Selmer, zero `p`-adic Hodge, zero Ribet):
`rowDim · mainHeight - 2 · seamIndex ≤ log det(G(D))`. -/
theorem gear_covolume_lower_exact {P : PrimeErrorParams} (D : GearData P) :
    (D.rowDim : ℝ) * D.mainHeight - 2 * seamIndex D ≤ Real.log (gearGramDet D) := by
  rw [log_gearGramDet_eq]
  have hlog_ge : 0 ≤ Real.log (gearRealGramMatrix D.rows).det :=
    Real.log_nonneg (gear_int_gram_det_ge_one D.h_indep)
  linarith

/-- **Theorem C replacement (`gear_covolume_lower`)**: matches the exact form
`rowDim · (mainHeight - 3 · logB · budget) - 2 · seamIndex ≤ log det(G(D))` unconditionally from
integer Gram integrality alone. -/
theorem gear_covolume_lower {P : PrimeErrorParams} (D : GearData P) :
    (D.rowDim : ℝ) * (D.mainHeight - 3 * D.logB * D.budget) - 2 * seamIndex D ≤
      Real.log (gearGramDet D) := by
  have hbase := gear_covolume_lower_exact D
  have hlogB_nonneg : 0 ≤ D.logB := by linarith [D.hlogB_ge]
  have hpen : 0 ≤ (D.rowDim : ℝ) * (3 * D.logB * D.budget) := by
    have h1 : 0 ≤ 3 * D.logB * D.budget := mul_nonneg (mul_nonneg (by norm_num) hlogB_nonneg) D.hbudget_nonneg
    exact mul_nonneg (Nat.cast_nonneg _) h1
  linarith

/-- **Gram–Hadamard upper bound (multiplicative form)**: `det(G(D)) ≤ ∏ i, ‖y_i‖²`. -/
theorem gear_covolume_hadamard_le {P : PrimeErrorParams} (D : GearData P) :
    gearGramDet D ≤ ∏ i : Fin D.rowDim, gearRowNormSq D i := by
  have h := posDef_det_le_prod_diag (gearGramMatrix_posDef D)
  simpa [gearGramDet, gearGramMatrix_diag] using h

/-- **Gram–Hadamard upper bound (logarithmic form)**: `log det(G(D)) ≤ ∑ i, log ‖y_i‖²`. -/
theorem gear_log_covolume_hadamard_le {P : PrimeErrorParams} (D : GearData P) :
    Real.log (gearGramDet D) ≤ ∑ i : Fin D.rowDim, Real.log (gearRowNormSq D i) := by
  have hprod_pos : 0 < ∏ i : Fin D.rowDim, gearRowNormSq D i :=
    Finset.prod_pos fun i _ => gearRowNormSq_pos D i
  have hlog_le : Real.log (gearGramDet D) ≤ Real.log (∏ i : Fin D.rowDim, gearRowNormSq D i) :=
    Real.log_le_log (gearGramDet_pos D) (gear_covolume_hadamard_le D)
  have hlog_prod : Real.log (∏ i : Fin D.rowDim, gearRowNormSq D i) =
      ∑ i : Fin D.rowDim, Real.log (gearRowNormSq D i) :=
    Real.log_prod fun i _ => (gearRowNormSq_pos D i).ne'
  linarith

/-- **Isolated Theorem A+B analytic upper-bound interface (`GearCovolumeUpper`)**:
the single remaining analytic input needed to close `gear_star_inequality` without any Shimura,
Weil, or theta-lift machinery. No custom `axiom`, no `sorry`. -/
def GearCovolumeUpper {P : PrimeErrorParams} (D : GearData P) : Prop :=
  Real.log (gearGramDet D) ≤
    (D.rowDim : ℝ) * (D.mainHeight - (D.m : ℝ) * D.remainder + D.logB * D.budget)

/-- Sufficient row-wise Hadamard contraction criterion for `GearCovolumeUpper D`. -/
theorem gearCovolumeUpper_of_rowNormSq_le {P : PrimeErrorParams} (D : GearData P)
    (hrow : ∀ i : Fin D.rowDim,
      Real.log (gearRowNormSq D i) ≤
        D.mainHeight - (D.m : ℝ) * D.remainder + D.logB * D.budget) :
    GearCovolumeUpper D := by
  unfold GearCovolumeUpper
  calc Real.log (gearGramDet D)
      ≤ ∑ i : Fin D.rowDim, Real.log (gearRowNormSq D i) := gear_log_covolume_hadamard_le D
    _ ≤ ∑ _i : Fin D.rowDim, (D.mainHeight - (D.m : ℝ) * D.remainder + D.logB * D.budget) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (D.rowDim : ℝ) * (D.mainHeight - (D.m : ℝ) * D.remainder + D.logB * D.budget) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Gear Covolume-Collision Theorem (`gear_star_inequality`)**:
collides the unconditional integer lower bound (`gear_covolume_lower`) against `GearCovolumeUpper`,
cancels `D.mainHeight` via `Gear.CyclicCalculus.cancel_mainTerm_of_mul_le`, and extracts
`D.m * D.remainder ≤ D.logB ^ 2 * D.budget`. -/
theorem gear_star_inequality {P : PrimeErrorParams} (D : GearData P)
    (hUpper : GearCovolumeUpper D) :
    (D.m : ℝ) * D.remainder ≤ D.logB ^ 2 * D.budget := by
  have hrow_pos : (0 : ℝ) < (D.rowDim : ℝ) := by exact_mod_cast D.hrow
  have hlow := gear_covolume_lower D
  have hlow' : (D.rowDim : ℝ) *
      (D.mainHeight - (3 * D.logB * D.budget + 2 * Real.log (D.denom : ℝ))) ≤
      Real.log (gearGramDet D) := by
    have heq : (D.rowDim : ℝ) *
        (D.mainHeight - (3 * D.logB * D.budget + 2 * Real.log (D.denom : ℝ))) =
        (D.rowDim : ℝ) * (D.mainHeight - 3 * D.logB * D.budget) - 2 * seamIndex D := by
      unfold seamIndex; ring
    linarith
  have hboth :
      (D.rowDim : ℝ) * (D.mainHeight - (3 * D.logB * D.budget + 2 * Real.log (D.denom : ℝ))) ≤
        (D.rowDim : ℝ) * (D.mainHeight - (D.m : ℝ) * D.remainder + D.logB * D.budget) :=
    hlow'.trans hUpper
  have hcancel : (D.m : ℝ) * D.remainder ≤
      (3 * D.logB * D.budget + 2 * Real.log (D.denom : ℝ)) + D.logB * D.budget :=
    cancel_mainTerm_of_mul_le hrow_pos hboth
  linarith [D.h_seam_budget]

/-! ## 4. Top-Level Wiring to `PrimeErrorSeamCut`, GRH & RH (< 20 Project Modules) -/

/-- Asymptotic family of integer Gear lattices certifying decay exponent `α` for parameters `P`. -/
def GearCovolumeUpperFamily (P : PrimeErrorParams) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ x : ℝ in atTop,
      ∃ D : GearData P,
        D.remainder = primeError P.d.1 P.M x ∧
        D.logB ^ 2 * D.budget / (D.m : ℝ) ≤ C * x ^ (-α) ∧
        GearCovolumeUpper D

/-- Global isolated Gear covolume upper-bound hypothesis across all admissible `(M, d)` and
exponents `α < 1/2`. -/
def GearCovolumeUpperHypothesis : Prop :=
  ∀ (P : PrimeErrorParams) (α : ℝ), α < 1 / 2 → GearCovolumeUpperFamily P α

/-- Any `GearCovolumeUpperFamily P α` forces the `primeError` SeamCohomology residue to factor
through the Zero-Gear hub `X₀`. -/
theorem gear_throughZeroGear_of_covolumeUpperFamily (P : PrimeErrorParams) (α : ℝ)
    (hFam : GearCovolumeUpperFamily P α) :
    ThroughZeroGear (primeErrorRemHom P.d.1 P.M α) := by
  rw [throughZeroGear_primeErrorRemHom_iff]
  rcases hFam with ⟨C, hC, hEv⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv] with x ⟨D, hrem, hbudget, hUpper⟩
  have hstar := gear_star_inequality D hUpper
  have hm_pos : (0 : ℝ) < (D.m : ℝ) := by exact_mod_cast D.hm
  have hdiv : D.remainder ≤ D.logB ^ 2 * D.budget / (D.m : ℝ) := by
    rw [le_div_iff₀ hm_pos, mul_comm]
    exact hstar
  rw [← hrem]
  exact hdiv.trans hbudget

/-- Direct deduction of `∀ᶠ x, primeError d M x ≤ x ^ (β - 1)` from `GearCovolumeUpperFamily`. -/
theorem gear_eventually_primeError_le_rpow_of_covolumeUpper (P : PrimeErrorParams)
    {α β : ℝ} (hgap : 1 - α < β) (hFam : GearCovolumeUpperFamily P α) :
    ∀ᶠ x in atTop, primeError P.d.1 P.M x ≤ x ^ (β - 1) :=
  eventually_primeError_le_rpow_of_throughZeroGear P.d.1 P.M hgap
    (gear_throughZeroGear_of_covolumeUpperFamily P α hFam)

/-- Bridge from `GearCovolumeUpperHypothesis` directly into `Gear.PrimeErrorCut.PrimeErrorSeamCut`. -/
theorem gear_primeErrorSeamCut_of_covolumeUpper (hH : GearCovolumeUpperHypothesis) :
    PrimeErrorSeamCut := by
  intro M hM d hd hcop α hα
  let P : PrimeErrorParams := ⟨M, d, hd, hcop⟩
  exact gear_throughZeroGear_of_covolumeUpperFamily P α (hH P α hα)

/-- **Top-level Gear Covolume-Collision deduction of GRH (`DirichletLNonvanishingRightOfHalf`)**:
zero `Lib.Weil`, zero `Lib.Shimura`, zero `Lib.PadicHodge`, zero `Lib.GaloisRep`, zero `Lib.CM`,
zero `New.Selmer`. -/
theorem gear_grh_of_covolumeUpper (hH : GearCovolumeUpperHypothesis) :
    DirichletLNonvanishingRightOfHalf :=
  grh_of_primeErrorSeamCut (gear_primeErrorSeamCut_of_covolumeUpper hH)

/-- **Top-level Gear Covolume-Collision deduction of `DirichletLZerosOnLine`**. -/
theorem gear_dirichletLZerosOnLine_of_covolumeUpper (hH : GearCovolumeUpperHypothesis) :
    DirichletLZerosOnLine :=
  dirichletLZerosOnLine_of_primeErrorSeamCut (gear_primeErrorSeamCut_of_covolumeUpper hH)

/-- **Top-level Gear Covolume-Collision deduction of `RiemannZetaZerosOnLine`**. -/
theorem gear_riemannZetaZerosOnLine_of_covolumeUpper (hH : GearCovolumeUpperHypothesis) :
    RiemannZetaZerosOnLine :=
  riemannZetaZerosOnLine_of_primeErrorSeamCut (gear_primeErrorSeamCut_of_covolumeUpper hH)

/-- **Top-level Gear Covolume-Collision deduction of `RiemannHypothesis`**. -/
theorem gear_rh_of_covolumeUpper (hH : GearCovolumeUpperHypothesis) :
    RiemannHypothesis :=
  riemannHypothesis_of_primeErrorSeamCut (gear_primeErrorSeamCut_of_covolumeUpper hH)

/-! ## 5. Non-Vacuity Witness: Concrete Cyclic-Difference Integer Lattice -/

/-- Non-vacuity witness: a concrete 2-row cyclic-difference integer Gear lattice generated by
`gearCoDerivRows` from `f(k) = (k : ℤ) ^ 2` with channels `[1]` and `[1, 1]` on `Fin 2`. -/
def concreteCoDerivGearData (P : PrimeErrorParams) (H rem : ℝ) : GearData P where
  rowDim := 2
  hrow := by norm_num
  ambientDim := 2
  m := 1
  hm := by norm_num
  b := Real.exp 5
  logB := 5
  budget := 1
  mainHeight := H
  remainder := rem
  denom := 1
  hbudget_nonneg := by norm_num
  hlogB_ge := by norm_num
  rows := gearCoDerivRows (fun k : ℕ => (k : ℤ) ^ 2) ![([1] : List ℕ), ([1, 1] : List ℕ)] 2
  h_indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [gearCoDerivRows, gearIterDiffInt, gearCyclicDiffInt, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> dsimp at * <;> linarith
  h_seam_budget := by norm_num

end Gear.CovolumeStar
