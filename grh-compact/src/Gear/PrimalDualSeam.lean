import Gear.PrimeErrorCut

/-!
# Self-Dual Primal–Dual Vaughan Decomposition & `SeamCohomology` Reduction to GRH

This module bridges the self-dual hyperbola / Vaughan decomposition at pivot `U = ⌊√x⌋₊` directly
into `Gear.PrimeErrorCut.PrimeErrorSeamCut` with **zero** dependency on `New.Data`, `Lib.Shimura`,
`Lib.Weil`, `Lib.PadicHodge`, or `Lib.CM`:

1. **Exact self-dual Vaughan identity (`vonMangoldt_selfDual_vaughan`, `vaughan_selfDual_primeError_decomp`)**:
   At the self-dual pivot `U = ⌊√x⌋₊`, the triple Type-II tail (`k, l > U`, `kl ≤ x`) vanishes
   identically, giving the exact 0-error decomposition for every `x ≥ 1`:
   `primeError d M x = primalSmall d M x + primalTypeIErr d M x - dualBilinearSeam d M x`.
2. **Elementary `O(x^{-1/2} log x)` decay of all primal terms (`primalSmall_add_typeIErr_mem_decaySubmodule`)**:
   Proved directly from MVT monotone telescoping on arithmetic progressions and Abel summation on
   `chiK`-twisted progressions (using only `d % 8 = 7` and `M.Coprime d`).
3. **`Ch1_SeamCohomology.ReducedH` class identity (`seamResidue_primeError_eq_neg_dualBilinear`)**:
   Modulo `decaySubmodule α` (`α < 1/2`), the SeamCohomology residue of `primeError d M` equals
   the negative SeamCohomology residue of `dualBilinearSeam d M`.
4. **Final theta-lift-free single cut target (`BilinearSeamOneSidedBound`) & GRH/RH deduction
   (`primeErrorSeamCut_of_bilinearSeamBound`, `grh_of_bilinearSeamBound`,
   `riemannHypothesis_of_bilinearSeamBound`)**.

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.PrimalDualSeam

open scoped BigOperators
open Filter Real Complex DirichletCharacter ZMod Finset Topology
open ArithmeticFunction ArithmeticFunction.Moebius
open Gear.PD.Ch1.SeamCohomology
open Gear.PD.OriginGearHub
open Gear.PrimeErrorCut

/-! ## 1. Elementary Calculus & Telescoping Helpers -/

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : √x ≤ √(x * x) := Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_mul_self hx0] at h1

private lemma abs_chiK_int_le_one (d : ℕ) [Fact d.Prime] (k : ℕ) :
    |(chiK d k : ℤ)| ≤ 1 := by
  simp only [chiK, quadraticChar_apply, quadraticCharFun]
  split_ifs <;> norm_num

private lemma abs_chiK_real_le_one (d : ℕ) [Fact d.Prime] (k : ℕ) :
    |(chiK d k : ℝ)| ≤ 1 := by
  exact_mod_cast abs_chiK_int_le_one d k

private lemma floor_div_natCast_eq (x : ℝ) (a : ℕ) : ⌊x / (a : ℝ)⌋₊ = ⌊x⌋₊ / a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases le_or_gt x 0 with hx | hx
  · have hxa : x / (a : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg a)
    rw [Nat.floor_eq_zero.mpr (by linarith), Nat.floor_eq_zero.mpr (by linarith)]
    simp
  · have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hxa : 0 ≤ x / (a : ℝ) := div_nonneg hx.le haR.le
    rw [Nat.floor_eq_iff hxa]
    constructor
    · rw [le_div_iff₀ haR]
      calc ((⌊x⌋₊ / a : ℕ) : ℝ) * a = ((⌊x⌋₊ / a * a : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ a
        _ ≤ x := Nat.floor_le hx.le
    · rw [div_lt_iff₀ haR]
      have hlt : ⌊x⌋₊ < (⌊x⌋₊ / a + 1) * a := by
        have h1 := Nat.div_add_mod ⌊x⌋₊ a
        have h2 := Nat.mod_lt ⌊x⌋₊ ha
        nlinarith
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hlt
      calc x < (⌊x⌋₊ : ℝ) + 1 := h1
        _ ≤ (((⌊x⌋₊ / a + 1) * a : ℕ) : ℝ) := h2
        _ = ((⌊x⌋₊ / a : ℕ) + 1) * a := by push_cast; ring

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

private lemma log_div_self_antitoneOn :
    AntitoneOn (fun t : ℝ => Real.log t / t) (Set.Ici (3 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    exact ((Real.continuousAt_log hx0).div continuousAt_id hx0).continuousWithinAt
  · intro x hx
    have hx3 : (3 : ℝ) < x := by simpa [interior_Ici] using hx
    have hx0 : x ≠ 0 := by linarith
    exact ((Real.differentiableAt_log hx0).div differentiableAt_id hx0).differentiableWithinAt
  · intro x hx
    have hx3 : (3 : ℝ) < x := by simpa [interior_Ici] using hx
    have hx0 : 0 < x := by linarith
    have hderiv : HasDerivAt (fun t : ℝ => Real.log t / t) ((1 - Real.log x) / x ^ 2) x := by
      have h := (Real.hasDerivAt_log hx0.ne').div (hasDerivAt_id' x) hx0.ne'
      convert h using 1
      field_simp [hx0.ne']
    rw [hderiv.deriv]
    have hlog : (1 : ℝ) ≤ Real.log x :=
      le_trans one_lt_log_three.le (Real.log_le_log (by norm_num) hx3.le)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

private lemma mvt_half_log_sq {a b : ℝ} (ha : 3 ≤ a) (hab : a < b) :
    Real.log b / b ≤ ((Real.log b) ^ 2 - (Real.log a) ^ 2) / (2 * (b - a)) ∧
    ((Real.log b) ^ 2 - (Real.log a) ^ 2) / (2 * (b - a)) ≤ Real.log a / a := by
  let F : ℝ → ℝ := fun t => (Real.log t) ^ 2 / 2
  have hcont : ContinuousOn F (Set.Icc a b) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (((Real.continuousAt_log ht0).pow 2).div_const 2).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (Real.log t / t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
    convert h using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => Real.log t / t) hab hcont hderiv
  have hEq : ((Real.log b) ^ 2 - (Real.log a) ^ 2) / (2 * (b - a)) = Real.log c / c := by
    rw [hslope]
    dsimp only [F]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hba]
  rw [hEq]
  exact ⟨log_div_self_antitoneOn (le_trans ha hc.1.le) (le_trans ha hab.le) hc.2.le,
    log_div_self_antitoneOn ha (le_trans ha hc.1.le) hc.1.le⟩

private lemma mvt_x_log_x_sub_x {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    Real.log a ≤ ((b * Real.log b - b) - (a * Real.log a - a)) / (b - a) ∧
    ((b * Real.log b - b) - (a * Real.log a - a)) / (b - a) ≤ Real.log b := by
  let F : ℝ → ℝ := fun t => t * Real.log t - t
  have hcont : ContinuousOn F (Set.Icc a b) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.mul (Real.continuousAt_log ht0)).sub continuousAt_id).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (Real.log t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h := ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id' t)
    convert h using 1
    field_simp [ht0]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F Real.log hab hcont hderiv
  have hEq : ((b * Real.log b - b) - (a * Real.log a - a)) / (b - a) = Real.log c := by
    simpa [F] using hslope.symm
  rw [hEq]
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith [hc.1]
  exact ⟨Real.log_le_log ha0 hc.1.le, Real.log_le_log hc0 hc.2.le⟩

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ => 2 * t ^ (-(1 / 2 : ℝ))) ?_ ?_
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg ht1) ht0.le)]
    have hlog := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    calc Real.log t / t ≤ (t ^ (1 / 2 : ℝ) / (1 / 2)) / t :=
          div_le_div_of_nonneg_right hlog ht0.le
      _ = 2 * (t ^ (1 / 2 : ℝ) * t ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = 2 * t ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add ht0]; norm_num
  · simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul 2

private lemma hasSum_telescoping_antitone {f : ℕ → ℝ} (hf_anti : Antitone f)
    (hf_tend : Tendsto f atTop (𝓝 0)) :
    HasSum (fun j => f j - f (j + 1)) (f 0) := by
  have hnonneg : ∀ j, 0 ≤ f j - f (j + 1) := fun j => sub_nonneg.mpr (hf_anti (Nat.le_succ j))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : (fun n => ∑ j ∈ range n, (f j - f (j + 1))) = fun n => f 0 - f n := by
    ext n
    simpa using Finset.sum_range_sub' f n
  rw [hsum]
  simpa using tendsto_const_nhds.sub hf_tend

private lemma abel_sum_Icc (g f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, g k * f k =
      (∑ k ∈ Icc 1 N, g k) * f (N + 1) +
        ∑ k ∈ Icc 1 N, (∑ j ∈ Icc 1 k, g j) * (f k - f (k + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, sum_insert hnotmem, sum_insert hnotmem, sum_insert hnotmem, ih]
    rw [hIcc, sum_insert hnotmem]
    ring

/-! ## 2. Exact Self-Dual Vaughan Identity at Pivot `U = ⌊√x⌋₊` -/

private lemma sum_moebius_divisors_eq_ite (m : ℕ) :
    ∑ d ∈ m.divisors, (moebius d : ℝ) = if m = 1 then 1 else 0 := by
  have h1 : (moebius * (zeta : ArithmeticFunction ℤ)) m = (1 : ArithmeticFunction ℤ) m := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have h2 : ∑ x ∈ m.divisorsAntidiagonal, moebius x.1 * (zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ m.divisors, moebius d := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => moebius a * (zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdiv : m / d ≠ 0 := by
      have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_divisors hd
      have hle : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)
      exact (Nat.div_pos hle (Nat.pos_of_mem_divisors hd)).ne'
    simp [ArithmeticFunction.zeta_apply, hdiv]
  rw [h2] at h1
  have hcast := congrArg (Int.cast (R := ℝ)) h1
  push_cast at hcast
  simpa using hcast

/-- **Exact self-dual Vaughan identity**: whenever `1 ≤ n < (U + 1)²`, the Type-II tail (`k, l > U`)
vanishes identically, yielding a 0-error pointwise decomposition of `vonMangoldt n`. -/
theorem vonMangoldt_selfDual_vaughan {U n : ℕ} (hn : 1 ≤ n) (hU : n < (U + 1) ^ 2) :
    vonMangoldt n =
      (if n ≤ U then vonMangoldt n else 0) +
      (∑ d ∈ n.divisors with d ≤ U, (moebius d : ℝ) * Real.log (n / d : ℕ)) -
      (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, if a * b ∣ n then (moebius a : ℝ) * vonMangoldt b else 0) := by
  have hn0 : n ≠ 0 := by omega
  -- Rewrite log(n/d) = ∑_{b | (n/d)} vonMangoldt b and split b ≤ U vs b > U
  have hstep1 :
      ∑ d ∈ n.divisors with d ≤ U, (moebius d : ℝ) * Real.log (n / d : ℕ) =
        (∑ d ∈ n.divisors with d ≤ U,
            ∑ b ∈ (n / d).divisors with b ≤ U, (moebius d : ℝ) * vonMangoldt b) +
        (∑ d ∈ n.divisors with d ≤ U,
            ∑ b ∈ (n / d).divisors with ¬(b ≤ U), (moebius d : ℝ) * vonMangoldt b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (n / d).divisors (fun b => b ≤ U)]
  -- First double sum equals ∑_{a,b ∈ Icc 1 U, ab | n} μ(a) Λ(b)
  have hpartA :
      ∑ d ∈ n.divisors with d ≤ U,
          ∑ b ∈ (n / d).divisors with b ≤ U, (moebius d : ℝ) * vonMangoldt b =
        ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, if a * b ∣ n then (moebius a : ℝ) * vonMangoldt b else 0 := by
    have hinner : ∀ a ∈ Icc 1 U,
        (if a ∣ n then ∑ b ∈ (n / a).divisors with b ≤ U, (moebius a : ℝ) * vonMangoldt b else 0) =
          ∑ b ∈ Icc 1 U, if a * b ∣ n then (moebius a : ℝ) * vonMangoldt b else 0 := by
      intro a ha
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      by_cases hadvd : a ∣ n
      · simp only [hadvd, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext b
        simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨hbdvd, _⟩, hbU⟩
          have hbpos : 1 ≤ b := Nat.pos_of_dvd_of_pos hbdvd
            (Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) (by omega))
          refine ⟨⟨hbpos, hbU⟩, ?_⟩
          rcases hadvd with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left q (by omega)] at hbdvd
          rcases hbdvd with ⟨r, rfl⟩
          exact ⟨r, by ring⟩
        · rintro ⟨⟨hb1, hbU⟩, habdvd⟩
          have hnd0 : n / a ≠ 0 :=
            (Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) (by omega)).ne'
          refine ⟨⟨?_, hnd0⟩, hbU⟩
          rcases habdvd with ⟨r, rfl⟩
          rw [mul_assoc, Nat.mul_div_cancel_left (b * r) (by omega)]
          exact ⟨r, rfl⟩
      · simp only [hadvd, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun b _ =>
          ite_eq_right_iff.mpr (fun hab => absurd (dvd_of_mul_right_dvd hab) hadvd)
    have houter :
        ∑ d ∈ n.divisors with d ≤ U,
            ∑ b ∈ (n / d).divisors with b ≤ U, (moebius d : ℝ) * vonMangoldt b =
          ∑ a ∈ Icc 1 U,
            if a ∣ n then ∑ b ∈ (n / a).divisors with b ≤ U, (moebius a : ℝ) * vonMangoldt b else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, haU⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), haU⟩, hdvd⟩
      · rintro ⟨⟨_, haU⟩, hdvd⟩
        exact ⟨⟨hdvd, hn0⟩, haU⟩
    rw [houter]
    exact Finset.sum_congr rfl hinner
  -- Second double sum: b > U and d | (n/b) automatically forces d ≤ U since n < (U + 1)^2
  have hpartB :
      ∑ d ∈ n.divisors with d ≤ U,
          ∑ b ∈ (n / d).divisors with ¬(b ≤ U), (moebius d : ℝ) * vonMangoldt b =
        if n ≤ U then 0 else vonMangoldt n := by
    have hswap :
        ∑ d ∈ n.divisors with d ≤ U,
            ∑ b ∈ (n / d).divisors with ¬(b ≤ U), (moebius d : ℝ) * vonMangoldt b =
          ∑ b ∈ n.divisors with ¬(b ≤ U),
            ∑ d ∈ (n / b).divisors, (moebius d : ℝ) * vonMangoldt b := by
      -- Rewrite both sides over `n.divisors ×ˢ n.divisors`
      have hL :
          ∑ d ∈ n.divisors with d ≤ U,
              ∑ b ∈ (n / d).divisors with ¬(b ≤ U), (moebius d : ℝ) * vonMangoldt b =
            ∑ d ∈ n.divisors, ∑ b ∈ n.divisors,
              if d ≤ U ∧ ¬(b ≤ U) ∧ d * b ∣ n then (moebius d : ℝ) * vonMangoldt b else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d hd => ?_
        by_cases hdU : d ≤ U
        · simp only [hdU, ↓reduceIte]
          have hddvd : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b
          simp only [mem_filter, Nat.mem_divisors, true_and]
          constructor
          · rintro ⟨⟨hbdvd, _⟩, hbU⟩
            have hdb : d * b ∣ n := by
              rcases hddvd with ⟨q, rfl⟩
              rw [Nat.mul_div_cancel_left q hdpos] at hbdvd
              rcases hbdvd with ⟨r, rfl⟩
              exact ⟨r, by ring⟩
            exact ⟨⟨dvd_of_mul_left_dvd hdb, hn0⟩, hbU, hdb⟩
          · rintro ⟨⟨_, _⟩, hbU, hdb⟩
            have hnd0 : n / d ≠ 0 :=
              (Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) hdpos).ne'
            refine ⟨⟨?_, hnd0⟩, hbU⟩
            rcases hdb with ⟨r, rfl⟩
            rw [mul_assoc, Nat.mul_div_cancel_left (b * r) hdpos]
            exact ⟨r, rfl⟩
        · simp only [hdU, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hR :
          ∑ b ∈ n.divisors with ¬(b ≤ U),
              ∑ d ∈ (n / b).divisors, (moebius d : ℝ) * vonMangoldt b =
            ∑ b ∈ n.divisors, ∑ d ∈ n.divisors,
              if d ≤ U ∧ ¬(b ≤ U) ∧ d * b ∣ n then (moebius d : ℝ) * vonMangoldt b else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        by_cases hbU : ¬(b ≤ U)
        · simp only [hbU, not_false_eq_true, ↓reduceIte, true_and]
          have hbdvd : b ∣ n := Nat.dvd_of_mem_divisors hb
          have hbpos : 0 < b := Nat.pos_of_mem_divisors hb
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d
          simp only [mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨hddvd, _⟩
            have hdb : d * b ∣ n := by
              rcases hbdvd with ⟨q, rfl⟩
              rw [Nat.mul_div_cancel_left q hbpos] at hddvd
              rcases hddvd with ⟨r, rfl⟩
              exact ⟨r, by ring⟩
            have hdle : d ≤ U := by
              by_contra hgt
              have h1 : U + 1 ≤ d := by omega
              have h2 : U + 1 ≤ b := by omega
              have h3 : (U + 1) ^ 2 ≤ d * b := by nlinarith
              have h4 : d * b ≤ n := Nat.le_of_dvd (by omega) hdb
              omega
            exact ⟨⟨dvd_of_mul_right_dvd hdb, hn0⟩, hdle, hdb⟩
          · rintro ⟨_, _, hdb⟩
            have hnb0 : n / b ≠ 0 :=
              (Nat.div_pos (Nat.le_of_dvd (by omega) hbdvd) hbpos).ne'
            refine ⟨?_, hnb0⟩
            rcases hdb with ⟨r, rfl⟩
            rw [show d * b * r = b * (d * r) by ring, Nat.mul_div_cancel_left (d * r) hbpos]
            exact ⟨r, rfl⟩
        · simp only [hbU, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    have hcol :
        ∑ b ∈ n.divisors with ¬(b ≤ U), ∑ d ∈ (n / b).divisors, (moebius d : ℝ) * vonMangoldt b =
          ∑ b ∈ n.divisors with ¬(b ≤ U), if b = n then vonMangoldt n else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.sum_mul, sum_moebius_divisors_eq_ite]
      have hbdvd : b ∣ n := Nat.dvd_of_mem_divisors (mem_filter.mp hb).1
      have hdiv1 : n / b = 1 ↔ b = n := by
        constructor
        · intro h
          have := Nat.mul_div_cancel' hbdvd
          rw [h, mul_one] at this
          exact this
        · rintro rfl
          exact Nat.div_self (by omega)
      by_cases hbn : b = n
      · have h1 : n / b = 1 := hdiv1.mpr hbn
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd hbn h),
          one_mul, hbn]
      · have h1 : n / b ≠ 1 := mt hdiv1.mp hbn
        simp only [h1, hbn, ↓reduceIte, zero_mul]
    rw [hcol, Finset.sum_ite_eq']
    by_cases hnU : n ≤ U
    · have hnot : n ∉ n.divisors.filter (fun b => ¬(b ≤ U)) := by simp [hnU]
      simp only [hnot, hnU, ↓reduceIte]
    · have hmem : n ∈ n.divisors.filter (fun b => ¬(b ≤ U)) :=
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩, hnU⟩
      simp only [hmem, hnU, ↓reduceIte]
  rw [hstep1, hpartA, hpartB]
  by_cases hnU : n ≤ U <;> simp [hnU]

/-! ## 3. Arithmetic Progression & Twisted Character Progression Asymptotics -/

/-- Twist indicator `1_{n ≡ 1 (mod M)} * (1 - χ_d(n))` matching `lambdaClass d M n`. -/
def twistIndicator (d M : ℕ) [Fact d.Prime] (n : ℕ) : ℝ :=
  (if (n : ZMod M) = 1 then (1 : ℝ) else 0) * (1 - (chiK d n : ℝ))

lemma lambdaClass_eq_twistIndicator_mul (d M : ℕ) [Fact d.Prime] (n : ℕ) :
    lambdaClass d M n = twistIndicator d M n * vonMangoldt n := by
  unfold lambdaClass twistIndicator
  by_cases h : (n : ZMod M) = 1
  · simp [h]; ring
  · simp [h]

/-- Canonical positive representative in `{1, ..., M}` of a residue class `u : ZMod M`. -/
def posRep (M : ℕ) (u : ZMod M) : ℕ :=
  if u.val = 0 then M else u.val

lemma posRep_ge_one {M : ℕ} [NeZero M] (u : ZMod M) : 1 ≤ posRep M u := by
  unfold posRep
  split_ifs with h
  · exact NeZero.one_le
  · omega

lemma posRep_le {M : ℕ} [NeZero M] (u : ZMod M) : posRep M u ≤ M := by
  unfold posRep
  split_ifs with h
  · exact le_rfl
  · exact (ZMod.val_lt u).le

lemma posRep_cast {M : ℕ} [NeZero M] (u : ZMod M) : ((posRep M u : ℕ) : ZMod M) = u := by
  unfold posRep
  split_ifs with h
  · rw [ZMod.natCast_self]
    exact (ZMod.val_eq_zero u).mp h |>.symm
  · exact ZMod.natCast_zmod_val u

/-- Stieltjes–Hurwitz telescoping term for the arithmetic progression `r + M * j`. -/
def apTelescopeTerm (M r j : ℕ) : ℝ :=
  Real.log (r + M * j : ℕ) / (r + M * j : ℕ) -
    ((Real.log (r + M * (j + 1) : ℕ)) ^ 2 - (Real.log (r + M * j : ℕ)) ^ 2) / (2 * M)

/-- Stieltjes–Hurwitz constant `C_AP(M, r)` for the arithmetic progression `r + M * j`. -/
def apStieltjesConst (M r : ℕ) : ℝ :=
  (∑' j : ℕ, apTelescopeTerm M r j) - (Real.log (r : ℕ)) ^ 2 / (2 * M)

private lemma apTelescopeTerm_bounds {M r j : ℕ} (hM : 0 < M) (h3 : 3 ≤ r + M * j) :
    0 ≤ apTelescopeTerm M r j ∧
    apTelescopeTerm M r j ≤
      Real.log (r + M * j : ℕ) / (r + M * j : ℕ) -
        Real.log (r + M * (j + 1) : ℕ) / (r + M * (j + 1) : ℕ) := by
  have ha : (3 : ℝ) ≤ (r + M * j : ℕ) := by exact_mod_cast h3
  have hab : ((r + M * j : ℕ) : ℝ) < ((r + M * (j + 1) : ℕ) : ℝ) := by
    push_cast; linarith [show (0 : ℝ) < M by exact_mod_cast hM]
  have hdiff : ((r + M * (j + 1) : ℕ) : ℝ) - ((r + M * j : ℕ) : ℝ) = (M : ℝ) := by
    push_cast; ring
  have hmvt := mvt_half_log_sq ha hab
  rw [hdiff] at hmvt
  unfold apTelescopeTerm
  constructor <;> linarith

private lemma summable_apTelescopeTerm {M r : ℕ} (hM : 0 < M) :
    Summable (apTelescopeTerm M r) := by
  let f : ℕ → ℝ := fun j => Real.log (r + M * (j + 3) : ℕ) / (r + M * (j + 3) : ℕ)
  have hf_anti : Antitone f := by
    intro i j hij
    have hi3 : (3 : ℝ) ≤ (r + M * (i + 3) : ℕ) := by
      have : 3 ≤ r + M * (i + 3) := by nlinarith
      exact_mod_cast this
    have hj3 : (3 : ℝ) ≤ (r + M * (j + 3) : ℕ) := by
      have : 3 ≤ r + M * (j + 3) := by nlinarith
      exact_mod_cast this
    have hle : ((r + M * (i + 3) : ℕ) : ℝ) ≤ ((r + M * (j + 3) : ℕ) : ℝ) := by
      have : r + M * (i + 3) ≤ r + M * (j + 3) := by nlinarith
      exact_mod_cast this
    exact log_div_self_antitoneOn hi3 hj3 hle
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have hgrow : Tendsto (fun j : ℕ => ((r + M * (j + 3) : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
      have : j ≤ r + M * (j + 3) := by nlinarith
      exact_mod_cast this
    exact tendsto_log_div_self_atTop.comp hgrow
  have hdom : Summable (fun j => f j - f (j + 1)) := (hasSum_telescoping_antitone hf_anti hf_tend).summable
  have hshift : Summable (fun j => apTelescopeTerm M r (j + 3)) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
    · exact (apTelescopeTerm_bounds hM (by nlinarith)).1
    · exact (apTelescopeTerm_bounds hM (by nlinarith)).2
  exact (summable_nat_add_iff 3).mp hshift

private lemma ap_log_div_bound {M r J : ℕ} (hM : 0 < M) (hJ3 : 3 ≤ J) :
    |∑ j ∈ range J, Real.log (r + M * j : ℕ) / (r + M * j : ℕ) -
        ((Real.log (r + M * J : ℕ)) ^ 2 / (2 * M) + apStieltjesConst M r)| ≤
      Real.log (r + M * J : ℕ) / (r + M * J : ℕ) := by
  have hs := summable_apTelescopeTerm (M := M) (r := r) hM
  have htel :
      ∑ j ∈ range J, apTelescopeTerm M r j =
        (∑ j ∈ range J, Real.log (r + M * j : ℕ) / (r + M * j : ℕ)) -
          ((Real.log (r + M * J : ℕ)) ^ 2 - (Real.log (r : ℕ)) ^ 2) / (2 * M) := by
    unfold apTelescopeTerm
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    congr 1
    have hsub := Finset.sum_range_sub (fun j => (Real.log (r + M * j : ℕ)) ^ 2) J
    simp only [mul_zero, add_zero] at hsub
    rw [hsub]
  have hrem :
      ∑ j ∈ range J, Real.log (r + M * j : ℕ) / (r + M * j : ℕ) -
          ((Real.log (r + M * J : ℕ)) ^ 2 / (2 * M) + apStieltjesConst M r) =
        -(∑' j : ℕ, apTelescopeTerm M r (j + J)) := by
    unfold apStieltjesConst
    have hsplit := hs.sum_add_tsum_nat_add J
    rw [htel, sub_div] at hsplit
    linarith
  rw [hrem, abs_neg]
  let f : ℕ → ℝ := fun j => Real.log (r + M * (j + J) : ℕ) / (r + M * (j + J) : ℕ)
  have hf_anti : Antitone f := by
    intro i j hij
    have hi3 : (3 : ℝ) ≤ (r + M * (i + J) : ℕ) := by
      have : 3 ≤ r + M * (i + J) := by nlinarith
      exact_mod_cast this
    have hj3 : (3 : ℝ) ≤ (r + M * (j + J) : ℕ) := by
      have : 3 ≤ r + M * (j + J) := by nlinarith
      exact_mod_cast this
    have hle : ((r + M * (i + J) : ℕ) : ℝ) ≤ ((r + M * (j + J) : ℕ) : ℝ) := by
      have : r + M * (i + J) ≤ r + M * (j + J) := by nlinarith
      exact_mod_cast this
    exact log_div_self_antitoneOn hi3 hj3 hle
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have hgrow : Tendsto (fun j : ℕ => ((r + M * (j + J) : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
      have : j ≤ r + M * (j + J) := by nlinarith
      exact_mod_cast this
    exact tendsto_log_div_self_atTop.comp hgrow
  have hhasSum := hasSum_telescoping_antitone hf_anti hf_tend
  have hnonneg : ∀ j, 0 ≤ apTelescopeTerm M r (j + J) :=
    fun j => (apTelescopeTerm_bounds hM (by nlinarith)).1
  have hle : ∀ j, apTelescopeTerm M r (j + J) ≤ f j - f (j + 1) := by
    intro j
    have hb := (apTelescopeTerm_bounds (M := M) (r := r) (j := j + J) hM (by nlinarith)).2
    have heq : j + J + 1 = j + 1 + J := by omega
    simpa [f, heq] using hb
  rw [abs_of_nonneg (tsum_nonneg hnonneg)]
  have htsum_le := Summable.tsum_le_tsum hle ((summable_nat_add_iff J).mpr hs) hhasSum.summable
  rw [hhasSum.tsum_eq] at htsum_le
  simpa [f] using htsum_le

private lemma ap_log_linear_bound {M r J : ℕ} (hM : 0 < M) (hr : 1 ≤ r) :
    |∑ j ∈ range J, Real.log (r + M * j : ℕ) -
        (((r + M * J : ℕ) : ℝ) * Real.log (r + M * J : ℕ) - (r + M * J : ℕ) -
          ((r : ℝ) * Real.log r - r)) / M| ≤
      Real.log (r + M * J : ℕ) := by
  let G : ℕ → ℝ := fun j =>
    (((r + M * j : ℕ) : ℝ) * Real.log (r + M * j : ℕ) - (r + M * j : ℕ)) / M
  have hstep : ∀ j, Real.log (r + M * j : ℕ) ≤ G (j + 1) - G j ∧
      G (j + 1) - G j ≤ Real.log (r + M * (j + 1) : ℕ) := by
    intro j
    have ha : (1 : ℝ) ≤ (r + M * j : ℕ) := by
      have : 1 ≤ r + M * j := by omega
      exact_mod_cast this
    have hab : ((r + M * j : ℕ) : ℝ) < ((r + M * (j + 1) : ℕ) : ℝ) := by
      push_cast; linarith [show (0 : ℝ) < M by exact_mod_cast hM]
    have hdiff : ((r + M * (j + 1) : ℕ) : ℝ) - ((r + M * j : ℕ) : ℝ) = (M : ℝ) := by
      push_cast; ring
    have hmvt := mvt_x_log_x_sub_x ha hab
    rw [hdiff] at hmvt
    have hG : G (j + 1) - G j =
        ((((r + M * (j + 1) : ℕ) : ℝ) * Real.log (r + M * (j + 1) : ℕ) - (r + M * (j + 1) : ℕ)) -
          (((r + M * j : ℕ) : ℝ) * Real.log (r + M * j : ℕ) - (r + M * j : ℕ))) / M := by
      dsimp only [G]; ring
    rw [hG]
    exact hmvt
  have hsumG : ∑ j ∈ range J, (G (j + 1) - G j) = G J - G 0 := Finset.sum_range_sub G J
  have hlow : ∑ j ∈ range J, Real.log (r + M * j : ℕ) ≤ G J - G 0 := by
    rw [← hsumG]
    exact Finset.sum_le_sum fun j _ => (hstep j).1
  have hup : G J - G 0 ≤ ∑ j ∈ range J, Real.log (r + M * (j + 1) : ℕ) := by
    rw [← hsumG]
    exact Finset.sum_le_sum fun j _ => (hstep j).2
  have hdiff_sum :
      (∑ j ∈ range J, Real.log (r + M * (j + 1) : ℕ)) -
        (∑ j ∈ range J, Real.log (r + M * j : ℕ)) =
      Real.log (r + M * J : ℕ) - Real.log r := by
    rw [← Finset.sum_sub_distrib]
    simpa using Finset.sum_range_sub (fun j => Real.log (r + M * j : ℕ)) J
  have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have hGJ0 : G J - G 0 =
      (((r + M * J : ℕ) : ℝ) * Real.log (r + M * J : ℕ) - (r + M * J : ℕ) -
        ((r : ℝ) * Real.log r - r)) / M := by
    dsimp only [G]; simp only [mul_zero, add_zero]; ring
  rw [← hGJ0, abs_le]
  constructor <;> linarith

/-- Partial character sum `∑_{1 ≤ k ≤ n, k ≡ u (mod M)} χ_d(k)`. -/
def twistedPartialSum (d M : ℕ) [Fact d.Prime] (u : ZMod M) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, if (k : ZMod M) = u then (chiK d k : ℝ) else 0

/-- Exact Abel-summation constant `C_tw(d, M, u)` for `∑_{k ≡ u (mod M)} χ_d(k) log(k) / k`. -/
def twistedLogConst (d M : ℕ) [Fact d.Prime] (u : ZMod M) : ℝ :=
  ∑' k : ℕ,
    twistedPartialSum d M u (k + 1) *
      (Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - Real.log (k + 2 : ℕ) / (k + 2 : ℕ))

private lemma chiK_sum_eq_zero {d : ℕ} [Fact d.Prime] (hd : d % 8 = 7) :
    ∑ v : ZMod d, (chiK d v : ℤ) = 0 := by
  have hd2 : d ≠ 2 := by omega
  have hne : chiK d ≠ 1 := by
    intro h1
    have hchar : ringChar (ZMod d) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hd2
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) hchar
    have ha0 : a ≠ 0 := by
      intro h0
      simp [h0] at ha
    have hval : chiK d a = (1 : DirichletCharacter ℤ d) a := congrFun (congrArg DFunLike.coe h1) a
    have hunit : IsUnit a := isUnit_iff_ne_zero.mpr ha0
    have hchi : chiK d a = -1 := by unfold chiK; convert ha
    have hone : (1 : DirichletCharacter ℤ d) a = 1 := MulChar.one_apply hunit
    omega
  exact MulChar.sum_eq_zero_of_ne_one hne

private lemma twistedPartialSum_period_zero {d M : ℕ} [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hcop : M.Coprime d) (u : ZMod M) (m : ℕ) :
    (∑ k ∈ Icc (m + 1) (m + d * M), if (k : ZMod M) = u then (chiK d k : ℝ) else 0) = 0 := by
  have hMpos : 0 < M := NeZero.pos M
  have hdpos : 0 < d := Nat.Prime.pos Fact.out
  -- Unique residue r0 ∈ [m+1, m+M] with (r0 : ZMod M) = u
  let offset : ℕ := (u - (m + 1 : ℕ)).val
  let r0 : ℕ := m + 1 + offset
  have hoff : offset < M := ZMod.val_lt _
  have hr0_mod : (r0 : ZMod M) = u := by
    dsimp only [r0, offset]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  -- Elements of Icc (m+1) (m + d*M) with k ≡ u (mod M) are precisely r0 + M*j for j ∈ range d
  have hfilter :
      (Icc (m + 1) (m + d * M)).filter (fun k : ℕ => (k : ZMod M) = u) =
        (Finset.range d).image (fun j => r0 + M * j) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hku⟩
      have hmod : k ≡ r0 [MOD M] :=
        (ZMod.natCast_eq_natCast_iff k r0 M).mp (hku.trans hr0_mod.symm)
      have hge : r0 ≤ k := by
        by_contra hlt
        have hdiff : r0 - k < M := by omega
        have hpos : 0 < r0 - k := by omega
        have hdvd : M ∣ r0 - k := (Nat.modEq_iff_dvd' (by omega)).mp hmod
        have := Nat.le_of_dvd hpos hdvd
        omega
      have hdvd : M ∣ k - r0 := (Nat.modEq_iff_dvd' hge).mp hmod.symm
      rcases hdvd with ⟨j, hj⟩
      refine ⟨j, ?_, by omega⟩
      by_contra hjge
      have hdj : d ≤ j := by omega
      have hMd : M * d ≤ M * j := Nat.mul_le_mul_left M hdj
      have hcomm : M * d = d * M := mul_comm M d
      have hr0_ge : m + 1 ≤ r0 := by omega
      have hkr : r0 + M * j = k := by omega
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : j + 1 ≤ d := by omega
        have : M * j + M ≤ d * M := by nlinarith
        omega
      · push_cast
        rw [hr0_mod, ZMod.natCast_self, zero_mul, add_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilter]
  have hinj : Set.InjOn (fun j : ℕ => r0 + M * j) (Finset.range d : Set ℕ) := by
    intro a _ b _ hab
    dsimp only at hab
    have : M * a = M * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hMpos this
  rw [Finset.sum_image hinj]
  have hsumZ :
      (∑ j ∈ range d, (chiK d (r0 + M * j) : ℤ)) = 0 := by
    have hcard :
        ∑ j ∈ range d, (chiK d (r0 + M * j) : ℤ) =
          ∑ x : ZMod d, (chiK d ((r0 : ZMod d) + (M : ZMod d) * x) : ℤ) := by
      refine Finset.sum_bij (fun j _ => (j : ZMod d)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [mem_range] at ha hb
        have hval := congrArg ZMod.val hab
        rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
        exact hval
      · intro x _
        exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
      · intro j _
        rfl
    rw [hcard]
    have hunitM : IsUnit (M : ZMod d) := (ZMod.isUnit_iff_coprime M d).mpr hcop
    let e : ZMod d ≃ ZMod d :=
      (Equiv.mulLeft₀ (M : ZMod d) hunitM.ne_zero).trans (Equiv.addLeft (r0 : ZMod d))
    have hbij :
        ∑ x : ZMod d, (chiK d ((r0 : ZMod d) + (M : ZMod d) * x) : ℤ) =
          ∑ v : ZMod d, (chiK d v : ℤ) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hbij]
    exact chiK_sum_eq_zero hd
  have hcast := congrArg (Int.cast (R := ℝ)) hsumZ
  simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_sum, Int.cast_zero] using hcast

private lemma abs_twistedPartialSum_le {d M : ℕ} [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hcop : M.Coprime d) (u : ZMod M) (n : ℕ) :
    |twistedPartialSum d M u n| ≤ d * M := by
  have hPpos : 0 < d * M := Nat.mul_pos (Nat.Prime.pos Fact.out) (NeZero.pos M)
  have hper : ∀ k, twistedPartialSum d M u (k + d * M) = twistedPartialSum d M u k := by
    intro k
    unfold twistedPartialSum
    have hsplit : Icc 1 (k + d * M) = Icc 1 k ∪ Icc (k + 1) (k + d * M) := by
      ext j; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 k) (Icc (k + 1) (k + d * M)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [mem_Icc] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj, twistedPartialSum_period_zero hd hcop u k, add_zero]
  have hred : twistedPartialSum d M u n = twistedPartialSum d M u (n % (d * M)) := by
    have hdiv := Nat.div_add_mod n (d * M)
    set q := n / (d * M)
    set r := n % (d * M)
    have hloop : ∀ t, twistedPartialSum d M u (d * M * t + r) = twistedPartialSum d M u r := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show d * M * (t + 1) + r = (d * M * t + r) + d * M by ring, hper, ih]
    rw [← hdiv, hloop]
  rw [hred]
  unfold twistedPartialSum
  calc |∑ k ∈ Icc 1 (n % (d * M)), if (k : ZMod M) = u then (chiK d k : ℝ) else 0|
      ≤ ∑ k ∈ Icc 1 (n % (d * M)), |if (k : ZMod M) = u then (chiK d k : ℝ) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Icc 1 (n % (d * M)), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact abs_chiK_real_le_one d k
        · norm_num
    _ = ((Icc 1 (n % (d * M))).card : ℝ) := by simp
    _ ≤ (d * M : ℕ) := by
        have hlt : n % (d * M) < d * M := Nat.mod_lt n hPpos
        have hcard : (Icc 1 (n % (d * M))).card ≤ d * M := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hcard
    _ = (d : ℝ) * M := by push_cast; ring

private lemma summable_twistedAbel {d M : ℕ} [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hcop : M.Coprime d) (u : ZMod M) :
    Summable (fun k : ℕ =>
      twistedPartialSum d M u (k + 1) *
        (Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - Real.log (k + 2 : ℕ) / (k + 2 : ℕ))) := by
  let f : ℕ → ℝ := fun k => Real.log (k + 3 : ℕ) / (k + 3 : ℕ)
  have hf_anti : Antitone f := by
    intro i j hij
    exact log_div_self_antitoneOn (Set.mem_Ici.mpr (by exact_mod_cast (show 3 ≤ i + 3 by omega)))
      (Set.mem_Ici.mpr (by exact_mod_cast (show 3 ≤ j + 3 by omega)))
      (by exact_mod_cast (show i + 3 ≤ j + 3 by omega))
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have hgrow : Tendsto (fun k : ℕ => ((k + 3 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (show k ≤ k + 3 by omega)
    exact tendsto_log_div_self_atTop.comp hgrow
  have hdom : Summable (fun k => ((d : ℝ) * M) * (f k - f (k + 1))) :=
    (hasSum_telescoping_antitone hf_anti hf_tend).summable.mul_left _
  have hshift : Summable (fun k : ℕ =>
      twistedPartialSum d M u ((k + 2) + 1) *
        (Real.log ((k + 2) + 1 : ℕ) / ((k + 2) + 1 : ℕ) -
          Real.log ((k + 2) + 2 : ℕ) / ((k + 2) + 2 : ℕ))) := by
    refine Summable.of_norm_bounded hdom fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hdiff_nn : 0 ≤ f k - f (k + 1) := sub_nonneg.mpr (hf_anti (Nat.le_succ k))
    have h1 : (k + 2) + 1 = k + 3 := by omega
    have h2 : (k + 2) + 2 = (k + 1) + 3 := by omega
    rw [h1, h2, show Real.log (k + 3 : ℕ) / (k + 3 : ℕ) - Real.log ((k + 1) + 3 : ℕ) / ((k + 1) + 3 : ℕ) =
      f k - f (k + 1) from rfl, abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_right (abs_twistedPartialSum_le hd hcop u (k + 3)) hdiff_nn
  exact (summable_nat_add_iff 2).mp hshift

private lemma twisted_log_div_bound {d M : ℕ} [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hcop : M.Coprime d) (u : ZMod M) {N : ℕ} (hN : 3 ≤ N) :
    |(∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
        (Real.log k / k)) - twistedLogConst d M u| ≤
      2 * (d : ℝ) * M * (Real.log (N + 1 : ℕ) / (N + 1 : ℕ)) := by
  let g : ℕ → ℝ := fun k => if (k : ZMod M) = u then (chiK d k : ℝ) else 0
  let f : ℕ → ℝ := fun k => Real.log k / k
  have habel := abel_sum_Icc g f N
  have hshift_sum :
      ∑ k ∈ Icc 1 N, (∑ j ∈ Icc 1 k, g j) * (f k - f (k + 1)) =
        ∑ k ∈ range N,
          twistedPartialSum d M u (k + 1) *
            (Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - Real.log (k + 2 : ℕ) / (k + 2 : ℕ)) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
    · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
    · intro k hk; rw [mem_range] at hk; exact ⟨k + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := by omega
      have hk2 : k - 1 + 2 = k + 1 := by omega
      simp only [hk1, hk2, twistedPartialSum, g, f]
  have hs := summable_twistedAbel hd hcop u
  have hsplit := hs.sum_add_tsum_nat_add N
  have hdiff :
      (∑ k ∈ Icc 1 N, g k * f k) - twistedLogConst d M u =
        twistedPartialSum d M u N * f (N + 1) -
          ∑' k : ℕ, twistedPartialSum d M u ((k + N) + 1) *
            (Real.log ((k + N) + 1 : ℕ) / ((k + N) + 1 : ℕ) -
              Real.log ((k + N) + 2 : ℕ) / ((k + N) + 2 : ℕ)) := by
    unfold twistedLogConst
    rw [← hsplit, habel, hshift_sum]
    simp only [twistedPartialSum, g]
    ring
  rw [hdiff]
  let ft : ℕ → ℝ := fun k => Real.log (k + N + 1 : ℕ) / (k + N + 1 : ℕ)
  have hft_anti : Antitone ft := by
    intro i j hij
    exact log_div_self_antitoneOn (Set.mem_Ici.mpr (by exact_mod_cast (show 3 ≤ i + N + 1 by omega)))
      (Set.mem_Ici.mpr (by exact_mod_cast (show 3 ≤ j + N + 1 by omega)))
      (by exact_mod_cast (show i + N + 1 ≤ j + N + 1 by omega))
  have hft_tend : Tendsto ft atTop (𝓝 0) := by
    have hgrow : Tendsto (fun k : ℕ => ((k + N + 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (show k ≤ k + N + 1 by omega)
    exact tendsto_log_div_self_atTop.comp hgrow
  have hhasSum := hasSum_telescoping_antitone hft_anti hft_tend
  have htail :
      |∑' k : ℕ, twistedPartialSum d M u ((k + N) + 1) *
          (Real.log ((k + N) + 1 : ℕ) / ((k + N) + 1 : ℕ) -
            Real.log ((k + N) + 2 : ℕ) / ((k + N) + 2 : ℕ))| ≤
        (d : ℝ) * M * (Real.log (N + 1 : ℕ) / (N + 1 : ℕ)) := by
    have hnorm_le := norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hs).norm
    rw [Real.norm_eq_abs] at hnorm_le
    refine hnorm_le.trans ?_
    have hpt : ∀ k,
        ‖twistedPartialSum d M u ((k + N) + 1) *
            (Real.log ((k + N) + 1 : ℕ) / ((k + N) + 1 : ℕ) -
              Real.log ((k + N) + 2 : ℕ) / ((k + N) + 2 : ℕ))‖ ≤
          ((d : ℝ) * M) * (ft k - ft (k + 1)) := by
      intro k
      rw [Real.norm_eq_abs, abs_mul]
      have hnn : 0 ≤ ft k - ft (k + 1) := sub_nonneg.mpr (hft_anti (Nat.le_succ k))
      have h2 : (k + N) + 2 = (k + 1) + N + 1 := by omega
      rw [h2, show Real.log (k + N + 1 : ℕ) / (k + N + 1 : ℕ) -
          Real.log ((k + 1) + N + 1 : ℕ) / ((k + 1) + N + 1 : ℕ) = ft k - ft (k + 1) from rfl,
        abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (abs_twistedPartialSum_le hd hcop u (k + N + 1)) hnn
    have hsum_le := Summable.tsum_le_tsum hpt ((summable_nat_add_iff N).mpr hs).norm
      (hhasSum.summable.mul_left _)
    rw [tsum_mul_left, hhasSum.tsum_eq] at hsum_le
    simpa [ft] using hsum_le
  have hfirst : |twistedPartialSum d M u N * f (N + 1)| ≤
      (d : ℝ) * M * (Real.log (N + 1 : ℕ) / (N + 1 : ℕ)) := by
    rw [abs_mul]
    have hfnn : 0 ≤ Real.log (N + 1 : ℕ) / (N + 1 : ℕ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 1 by omega)))
        (Nat.cast_nonneg _)
    have hfeq : f (N + 1) = Real.log (N + 1 : ℕ) / (N + 1 : ℕ) := rfl
    rw [hfeq, abs_of_nonneg hfnn]
    exact mul_le_mul_of_nonneg_right (abs_twistedPartialSum_le hd hcop u N) hfnn
  calc |twistedPartialSum d M u N * f (N + 1) -
          ∑' k : ℕ, twistedPartialSum d M u ((k + N) + 1) *
            (Real.log ((k + N) + 1 : ℕ) / ((k + N) + 1 : ℕ) -
              Real.log ((k + N) + 2 : ℕ) / ((k + N) + 2 : ℕ))|
      ≤ |twistedPartialSum d M u N * f (N + 1)| +
          |∑' k : ℕ, twistedPartialSum d M u ((k + N) + 1) *
            (Real.log ((k + N) + 1 : ℕ) / ((k + N) + 1 : ℕ) -
              Real.log ((k + N) + 2 : ℕ) / ((k + N) + 2 : ℕ))| := abs_sub _ _
    _ ≤ (d : ℝ) * M * (Real.log (N + 1 : ℕ) / (N + 1 : ℕ)) +
          (d : ℝ) * M * (Real.log (N + 1 : ℕ) / (N + 1 : ℕ)) := add_le_add hfirst htail
    _ = 2 * (d : ℝ) * M * (Real.log (N + 1 : ℕ) / (N + 1 : ℕ)) := by ring

private lemma twisted_log_linear_bound {d M : ℕ} [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hcop : M.Coprime d) (u : ZMod M) (N : ℕ) :
    |∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) * Real.log k| ≤
      2 * (d : ℝ) * M * Real.log (N + 1 : ℕ) := by
  let g : ℕ → ℝ := fun k => if (k : ZMod M) = u then (chiK d k : ℝ) else 0
  have habel := abel_sum_Icc g (fun k => Real.log k) N
  rw [habel]
  have hlog_nn : 0 ≤ Real.log (N + 1 : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 1 by omega))
  have h1 : |(∑ k ∈ Icc 1 N, g k) * Real.log ((N + 1 : ℕ) : ℝ)| ≤
      (d : ℝ) * M * Real.log (N + 1 : ℕ) := by
    rw [abs_mul, abs_of_nonneg hlog_nn]
    exact mul_le_mul_of_nonneg_right (abs_twistedPartialSum_le hd hcop u N) hlog_nn
  have h2 : |∑ k ∈ Icc 1 N, (∑ j ∈ Icc 1 k, g j) * (Real.log k - Real.log ((k + 1 : ℕ) : ℝ))| ≤
      (d : ℝ) * M * Real.log (N + 1 : ℕ) := by
    calc |∑ k ∈ Icc 1 N, (∑ j ∈ Icc 1 k, g j) * (Real.log k - Real.log ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ k ∈ Icc 1 N, |(∑ j ∈ Icc 1 k, g j) * (Real.log k - Real.log ((k + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 N, ((d : ℝ) * M) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mem_Icc] at hk
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
          have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_le_log hk0 (by exact_mod_cast (show k ≤ k + 1 by omega))
          rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact mul_le_mul_of_nonneg_right (abs_twistedPartialSum_le hd hcop u k)
            (sub_nonneg.mpr hle)
      _ = ((d : ℝ) * M) * ∑ k ∈ Icc 1 N, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) := by
          rw [← Finset.mul_sum]
      _ = ((d : ℝ) * M) * Real.log (N + 1 : ℕ) := by
          congr 1
          have htel : ∀ n : ℕ,
              ∑ k ∈ Icc 1 n, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) = Real.log (n + 1 : ℕ) := by
            intro n
            induction n with
            | zero => simp
            | succ m ih =>
              have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
                ext k; simp only [mem_Icc, mem_insert]; omega
              rw [hIcc, sum_insert (by simp), ih]
              ring
          exact htel N
  have hcast1 : Real.log ((N : ℝ) + 1) = Real.log ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hcast2 : ∀ k : ℕ, Real.log ((k : ℝ) + 1) = Real.log ((k + 1 : ℕ) : ℝ) := fun k => by
    push_cast; rfl
  calc |(∑ k ∈ Icc 1 N, g k) * Real.log (↑(N + 1)) +
          ∑ k ∈ Icc 1 N, (∑ j ∈ Icc 1 k, g j) * (Real.log ↑k - Real.log (↑(k + 1)))|
      ≤ |(∑ k ∈ Icc 1 N, g k) * Real.log (↑(N + 1))| +
          |∑ k ∈ Icc 1 N, (∑ j ∈ Icc 1 k, g j) * (Real.log ↑k - Real.log (↑(k + 1)))| :=
        abs_add_le _ _
    _ ≤ (d : ℝ) * M * Real.log (N + 1 : ℕ) + (d : ℝ) * M * Real.log (N + 1 : ℕ) :=
        add_le_add h1 h2
    _ = 2 * (d : ℝ) * M * Real.log (N + 1 : ℕ) := by ring

/-! ## 4. Self-Dual Primal–Dual Decomposition of `primeError d M x` -/

/-- Raw Type-I inner sum at divisor `a ≤ ⌊√x⌋₊`. -/
def typeIRawTerm (d M : ℕ) [Fact d.Prime] (a : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (⌊x⌋₊ / a),
    twistIndicator d M (a * k) * Real.log k * (1 / (k : ℝ) - (a : ℝ) / x)

/-- Smooth Type-I main term at divisor `a ≤ ⌊√x⌋₊` (zero when `¬ M.Coprime a`). -/
def typeISmoothTerm (d M : ℕ) [Fact d.Prime] (a : ℕ) (x : ℝ) : ℝ :=
  if M.Coprime a then
    let u : ZMod M := (a : ZMod M)⁻¹
    let r : ℕ := posRep M u
    let y : ℝ := x / (a : ℝ)
    (Real.log y) ^ 2 / (2 * M) - (Real.log y - 1) / M + apStieltjesConst M r -
      (chiK d a : ℝ) * twistedLogConst d M u
  else 0

/-- Primal small-tail contribution `-x⁻¹ ∑_{n ≤ ⌊√x⌋₊} λ(n)` (pure `O(x^{-1/2} log x)`). -/
def primalSmall (d M : ℕ) [Fact d.Prime] (x : ℝ) : ℝ :=
  -(∑ n ∈ Icc 1 ⌊√x⌋₊, lambdaClass d M n) / x

/-- Raw primal Type-I sum `W₁(d, M, x)` over `a ≤ ⌊√x⌋₊`. -/
def primalTypeIRaw (d M : ℕ) [Fact d.Prime] (x : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 ⌊√x⌋₊, (moebius a : ℝ) / (a : ℝ) * typeIRawTerm d M a x

/-- Smooth primal Type-I main term `M₁(d, M, x)` over `a ≤ ⌊√x⌋₊`. -/
def primalTypeIMain (d M : ℕ) [Fact d.Prime] (x : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 ⌊√x⌋₊, (moebius a : ℝ) / (a : ℝ) * typeISmoothTerm d M a x

/-- Primal Type-I discrete remainder `W₁ - M₁` (pure `O(x^{-1/2} log x)`). -/
def primalTypeIErr (d M : ℕ) [Fact d.Prime] (x : ℝ) : ℝ :=
  primalTypeIRaw d M x - primalTypeIMain d M x

/-- Raw self-dual primal–dual bilinear pairing `W₂(d, M, x)` over `a, b ≤ ⌊√x⌋₊`, `ab r ≤ ⌊x⌋₊`. -/
def dualBilinearRaw (d M : ℕ) [Fact d.Prime] (x : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 ⌊√x⌋₊, ∑ b ∈ Icc 1 ⌊√x⌋₊,
    (moebius a : ℝ) * vonMangoldt b *
      ∑ r ∈ Icc 1 (⌊x⌋₊ / (a * b)),
        twistIndicator d M (a * b * r) * (1 / ((a * b * r : ℕ) : ℝ) - 1 / x)

/-- Centered self-dual primal–dual bilinear seam `dualBilinearSeam d M x`: the sole remaining
bilinear pairing operator after subtracting the explicit smooth main terms. -/
def dualBilinearSeam (d M : ℕ) [Fact d.Prime] [NeZero M] (x : ℝ) : ℝ :=
  dualBilinearRaw d M x - primalTypeIMain d M x -
    (∑ n ∈ Icc 1 ⌊√x⌋₊, lambdaClass d M n / (n : ℝ)) +
    x.log / (Nat.totient M : ℝ) + (logDerivMean d M 1).re

/-- **Theorem 1: Exact 0-error self-dual Vaughan decomposition of `primeError d M x`** at the
self-dual pivot `U = ⌊√x⌋₊` for every `x ≥ 1`. -/
theorem vaughan_selfDual_primeError_decomp
    (d M : ℕ) [Fact d.Prime] [NeZero M] (x : ℝ) (hx : 1 ≤ x) :
    primeError d M x =
      primalSmall d M x + primalTypeIErr d M x - dualBilinearSeam d M x := by
  have hx0 : 0 < x := by linarith
  set U := ⌊√x⌋₊ with hUdef
  set X := ⌊x⌋₊ with hXdef
  have hUX : U ≤ X := by
    rw [hUdef, hXdef]
    exact Nat.floor_mono (sqrt_le_self_of_one_le hx)
  have hXlt : X < (U + 1) ^ 2 := by
    have hsqrt : √x < (U : ℝ) + 1 := Nat.lt_floor_add_one √x
    have hsq : x < ((U : ℝ) + 1) ^ 2 := by
      have h1 : (√x) ^ 2 < ((U : ℝ) + 1) ^ 2 :=
        pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg x) (by norm_num)
      rwa [Real.sq_sqrt hx0.le] at h1
    have hXle : (X : ℝ) ≤ x := Nat.floor_le hx0.le
    have hltR : (X : ℝ) < (((U + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hltR
  -- Rewrite lambdaSum 0 x - lambdaSum 1 x as ∑_{n ∈ Icc 1 X} λ(n) * (1/n - 1/x)
  have hmain :
      lambdaSum d M 0 x - lambdaSum d M 1 x =
        ∑ n ∈ Icc 1 X, lambdaClass d M n * (1 / (n : ℝ) - 1 / x) := by
    unfold lambdaSum
    simp only [pow_zero, pow_one, div_one, mul_one]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hn).1; omega)
    field_simp [hn0, hx0.ne']
  -- Substitute `vonMangoldt_selfDual_vaughan` term by term
  have hvaugh :
      ∑ n ∈ Icc 1 X, lambdaClass d M n * (1 / (n : ℝ) - 1 / x) =
        (∑ n ∈ Icc 1 U, lambdaClass d M n * (1 / (n : ℝ) - 1 / x)) +
          primalTypeIRaw d M x - dualBilinearRaw d M x := by
    have hpt :
        ∑ n ∈ Icc 1 X, lambdaClass d M n * (1 / (n : ℝ) - 1 / x) =
          (∑ n ∈ Icc 1 X,
              if n ≤ U then lambdaClass d M n * (1 / (n : ℝ) - 1 / x) else 0) +
          (∑ n ∈ Icc 1 X,
              (∑ a ∈ n.divisors with a ≤ U,
                (moebius a : ℝ) * Real.log (n / a : ℕ)) *
                (twistIndicator d M n * (1 / (n : ℝ) - 1 / x))) -
          (∑ n ∈ Icc 1 X,
              (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, if a * b ∣ n then (moebius a : ℝ) * vonMangoldt b else 0) *
                (twistIndicator d M n * (1 / (n : ℝ) - 1 / x))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hnlt : n < (U + 1) ^ 2 := lt_of_le_of_lt (mem_Icc.mp hn).2 hXlt
      have hv := vonMangoldt_selfDual_vaughan hn1 hnlt
      conv_lhs => rw [lambdaClass_eq_twistIndicator_mul, hv]
      conv_rhs => rw [lambdaClass_eq_twistIndicator_mul]
      split_ifs <;> ring
    rw [hpt]
    -- Part 0: filter `n ≤ U` on `Icc 1 X` equals `Icc 1 U`
    have h0 :
        (∑ n ∈ Icc 1 X, if n ≤ U then lambdaClass d M n * (1 / (n : ℝ) - 1 / x) else 0) =
          ∑ n ∈ Icc 1 U, lambdaClass d M n * (1 / (n : ℝ) - 1 / x) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [mem_filter, mem_Icc]; omega
    -- Part 1: swap sums over `n ∈ Icc 1 X` and `a | n, a ≤ U` -> `primalTypeIRaw`
    have h1 :
        (∑ n ∈ Icc 1 X,
            (∑ a ∈ n.divisors with a ≤ U, (moebius a : ℝ) * Real.log (n / a : ℕ)) *
              (twistIndicator d M n * (1 / (n : ℝ) - 1 / x))) =
          primalTypeIRaw d M x := by
      have hL :
          (∑ n ∈ Icc 1 X,
              (∑ a ∈ n.divisors with a ≤ U, (moebius a : ℝ) * Real.log (n / a : ℕ)) *
                (twistIndicator d M n * (1 / (n : ℝ) - 1 / x))) =
            ∑ n ∈ Icc 1 X, ∑ a ∈ Icc 1 U,
              if a ∣ n then (moebius a : ℝ) * Real.log (n / a : ℕ) *
                (twistIndicator d M n * (1 / (n : ℝ) - 1 / x)) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        rw [Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨hdvd, _⟩, haU⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), haU⟩, hdvd⟩
        · rintro ⟨⟨_, haU⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, haU⟩
      rw [hL, Finset.sum_comm]
      unfold primalTypeIRaw typeIRawTerm
      rw [← hUdef, ← hXdef]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / a) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega),
          Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ hdiv
        simp only [mem_filter] at hn₁ hn₂
        calc n₁ = a * (n₁ / a) := (Nat.mul_div_cancel' hn₁.2).symm
          _ = a * (n₂ / a) := by rw [hdiv]
          _ = n₂ := Nat.mul_div_cancel' hn₂.2
      · intro k hk
        rw [mem_Icc] at hk
        refine ⟨a * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hk.2⟩, ⟨k, rfl⟩⟩
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn
        have hmul : a * (n / a) = n := Nat.mul_div_cancel' hn.2
        have hk0 : ((n / a : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega)).ne'
        have hnR : (n : ℝ) = (a : ℝ) * ((n / a : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [hmul, hnR]
        field_simp [ha0, hk0, hx0.ne']
    -- Part 2: swap sums over `n ∈ Icc 1 X` and `a, b ∈ Icc 1 U` -> `dualBilinearRaw`
    have h2 :
        (∑ n ∈ Icc 1 X,
            (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, if a * b ∣ n then (moebius a : ℝ) * vonMangoldt b else 0) *
              (twistIndicator d M n * (1 / (n : ℝ) - 1 / x))) =
          dualBilinearRaw d M x := by
      have hpush :
          (∑ n ∈ Icc 1 X,
              (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, if a * b ∣ n then (moebius a : ℝ) * vonMangoldt b else 0) *
                (twistIndicator d M n * (1 / (n : ℝ) - 1 / x))) =
            ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U,
              ∑ n ∈ Icc 1 X,
                if a * b ∣ n then
                  (moebius a : ℝ) * vonMangoldt b * (twistIndicator d M n * (1 / (n : ℝ) - 1 / x))
                else 0 := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      rw [hpush]
      unfold dualBilinearRaw
      rw [← hUdef, ← hXdef]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      have hab1 : 1 ≤ a * b := Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / (a * b)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega),
          Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ hdiv
        simp only [mem_filter] at hn₁ hn₂
        calc n₁ = (a * b) * (n₁ / (a * b)) := (Nat.mul_div_cancel' hn₁.2).symm
          _ = (a * b) * (n₂ / (a * b)) := by rw [hdiv]
          _ = n₂ := Nat.mul_div_cancel' hn₂.2
      · intro r hr
        rw [mem_Icc] at hr
        refine ⟨a * b * r, ?_, Nat.mul_div_cancel_left r (by omega)⟩
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hr.2⟩, ⟨r, rfl⟩⟩
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn
        have hmul : a * b * (n / (a * b)) = n := Nat.mul_div_cancel' hn.2
        rw [hmul]
    rw [h0, h1, h2]
  have hsplit0 :
      ∑ n ∈ Icc 1 U, lambdaClass d M n * (1 / (n : ℝ) - 1 / x) =
        (∑ n ∈ Icc 1 U, lambdaClass d M n / (n : ℝ)) + primalSmall d M x := by
    unfold primalSmall
    rw [← hUdef, neg_div, Finset.sum_div, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  unfold primeError primalTypeIErr dualBilinearSeam
  rw [hmain, hvaugh, hsplit0]
  rw [← hUdef]
  ring

/-! ## 5. Elementary `O(x^{-1/2} log x)` Bound for `primalSmall + primalTypeIErr` -/

private lemma ap_linear_err_bound {M r J : ℕ} {y : ℝ} (hM : 0 < M) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hy3 : 3 ≤ y) (hT_ge_y : y ≤ ((r + M * J : ℕ) : ℝ))
    (hT_le : ((r + M * J : ℕ) : ℝ) ≤ y + M) :
    |(1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ)) - (Real.log y - 1) / M| ≤
      (4 * M + 2) * (Real.log (y + M + 1) + 1) / y := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hy0 : 0 < y := by linarith
  set T := ((r + M * J : ℕ) : ℝ)
  have hT_pos : 0 < T := by linarith
  have hlog_yM_nn : 0 ≤ Real.log (y + M + 1) := Real.log_nonneg (by linarith)
  have hlogT_le : Real.log T ≤ Real.log (y + M + 1) := Real.log_le_log hT_pos (by linarith)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hb := ap_log_linear_bound (M := M) (r := r) (J := J) hM hr1
  have hsplit :
      (1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ)) - (Real.log y - 1) / M =
        (1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ) -
            (T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / M) +
        ((T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / (M * y) -
          (Real.log y - 1) / M) := by
    field_simp [hy0.ne', hMR.ne']; ring
  rw [hsplit]
  have hterm1 :
      |(1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ) -
          (T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / M)| ≤
        Real.log (y + M + 1) / y := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / y), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hb.trans hlogT_le) hy0.le
  have hterm2 :
      |(T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / (M * y) -
        (Real.log y - 1) / M| ≤
        (4 * M + 1) * (Real.log (y + M + 1) + 1) / y := by
    have hrew :
        (T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / (M * y) -
          (Real.log y - 1) / M =
          ((T - y) * (Real.log T - 1) + y * (Real.log T - Real.log y) -
            ((r : ℝ) * Real.log r - r)) / (M * y) := by
      field_simp [hMR.ne', hy0.ne']; ring
    rw [hrew, abs_div, abs_of_pos (mul_pos hMR hy0)]
    have hlogdiff : 0 ≤ Real.log T - Real.log y :=
      sub_nonneg.mpr (Real.log_le_log hy0 hT_ge_y)
    have hlogdiff_le : Real.log T - Real.log y ≤ (T - y) / y := by
      rw [← Real.log_div hT_pos.ne' hy0.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hT_pos hy0)
      convert h1 using 1
      field_simp [hy0.ne']
    have hp1 : |(T - y) * (Real.log T - 1)| ≤ M * (Real.log (y + M + 1) + 1) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ T - y)]
      have : |Real.log T - 1| ≤ Real.log (y + M + 1) + 1 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul (by linarith) this (abs_nonneg _) hMR.le
    have hp2 : |y * (Real.log T - Real.log y)| ≤ M := by
      rw [abs_mul, abs_of_pos hy0, abs_of_nonneg hlogdiff]
      have : y * ((T - y) / y) = T - y := mul_div_cancel₀ _ hy0.ne'
      calc y * (Real.log T - Real.log y) ≤ y * ((T - y) / y) :=
            mul_le_mul_of_nonneg_left hlogdiff_le hy0.le
        _ = T - y := this
        _ ≤ M := by linarith
    have hp3 : |(r : ℝ) * Real.log r - r| ≤ M * (Real.log (y + M + 1) + 1) := by
      have hrR : (r : ℝ) ≤ M := by exact_mod_cast hrM
      have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hlr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1R
      have hlr_le : Real.log (r : ℝ) ≤ Real.log (y + M + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      calc |(r : ℝ) * Real.log r - r|
          ≤ |(r : ℝ) * Real.log r| + |(r : ℝ)| := abs_sub _ _
        _ = (r : ℝ) * Real.log r + r := by
            rw [abs_of_nonneg (mul_nonneg (by linarith) hlr_nn),
              abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)]
        _ ≤ M * Real.log (y + M + 1) + M := by nlinarith
        _ = M * (Real.log (y + M + 1) + 1) := by ring
    have hnum :
        |(T - y) * (Real.log T - 1) + y * (Real.log T - Real.log y) -
          ((r : ℝ) * Real.log r - r)| ≤
          (3 * M) * (Real.log (y + M + 1) + 1) := by
      calc |(T - y) * (Real.log T - 1) + y * (Real.log T - Real.log y) -
            ((r : ℝ) * Real.log r - r)|
          ≤ |(T - y) * (Real.log T - 1) + y * (Real.log T - Real.log y)| +
              |(r : ℝ) * Real.log r - r| := abs_sub _ _
        _ ≤ |(T - y) * (Real.log T - 1)| + |y * (Real.log T - Real.log y)| +
              |(r : ℝ) * Real.log r - r| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ M * (Real.log (y + M + 1) + 1) + M + M * (Real.log (y + M + 1) + 1) := by linarith
        _ ≤ (3 * M) * (Real.log (y + M + 1) + 1) := by nlinarith
    calc |(T - y) * (Real.log T - 1) + y * (Real.log T - Real.log y) -
          ((r : ℝ) * Real.log r - r)| / (M * y)
        ≤ (3 * M) * (Real.log (y + M + 1) + 1) / (M * y) :=
          div_le_div_of_nonneg_right hnum (mul_pos hMR hy0).le
      _ = 3 * (Real.log (y + M + 1) + 1) / y := by field_simp [hMR.ne', hy0.ne']
      _ ≤ (4 * M + 1) * (Real.log (y + M + 1) + 1) / y := by
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
          exact div_le_div_of_nonneg_right (by nlinarith) hy0.le
  calc |(1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ) -
          (T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / M) +
        ((T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / (M * y) -
          (Real.log y - 1) / M)|
      ≤ |(1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ) -
          (T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / M)| +
        |(T * Real.log T - T - ((r : ℝ) * Real.log r - r)) / (M * y) -
          (Real.log y - 1) / M| := abs_add_le _ _
    _ ≤ Real.log (y + M + 1) / y + (4 * M + 1) * (Real.log (y + M + 1) + 1) / y :=
        add_le_add hterm1 hterm2
    _ ≤ (4 * M + 2) * (Real.log (y + M + 1) + 1) / y := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hy0.le

private lemma abs_typeI_err_at_a {d M : ℕ} [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hcop : M.Coprime d) {a : ℕ} (ha : 1 ≤ a) {x : ℝ}
    (hy : (3 * M + 4 : ℝ) ≤ x / (a : ℝ)) :
    |typeIRawTerm d M a x - typeISmoothTerm d M a x| ≤
      (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (x / (a : ℝ) + M + 1) + 1) / (x / (a : ℝ)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  set y := x / (a : ℝ) with hydef
  have hy3 : (3 : ℝ) ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by
    have : x = y * a := by rw [hydef, div_mul_cancel₀ _ ha0.ne']
    nlinarith
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog_yM_nn : 0 ≤ Real.log (y + M + 1) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log y ≤ Real.log (y + M + 1) := Real.log_le_log hy0 (by linarith)
  by_cases hca : M.Coprime a
  · -- Coprime case: `a * k ≡ 1 (mod M) ↔ k ≡ u (mod M)` with `u = (a : ZMod M)⁻¹`
    let u : ZMod M := (a : ZMod M)⁻¹
    let r : ℕ := posRep M u
    have hr1 : 1 ≤ r := posRep_ge_one u
    have hrM : r ≤ M := posRep_le u
    have hrcast : ((r : ℕ) : ZMod M) = u := posRep_cast u
    have hau : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime a M).mpr hca.symm
    have hak_iff : ∀ k : ℕ, ((a * k : ℕ) : ZMod M) = 1 ↔ (k : ZMod M) = u := by
      intro k
      push_cast
      constructor
      · intro h
        calc (k : ZMod M) = u * ((a : ZMod M) * (k : ZMod M)) := by
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ hau, one_mul]
          _ = u := by rw [h, mul_one]
      · intro h
        rw [h, ZMod.mul_inv_of_unit _ hau]
    set N := ⌊x⌋₊ / a with hNdef
    have hN_eq : N = ⌊y⌋₊ := by
      rw [hNdef, hydef]
      exact (floor_div_natCast_eq x a).symm
    have hN_ge : 3 * M + 3 ≤ N := by
      rw [hN_eq]
      have : (3 * M + 3 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact this
    have hNy_le : (N : ℝ) ≤ y := by rw [hN_eq]; exact Nat.floor_le hy0.le
    have hy_lt_N1 : y < (N : ℝ) + 1 := by rw [hN_eq]; exact Nat.lt_floor_add_one y
    -- Split `typeIRawTerm` into untwisted AP sum minus `chiK d a` times twisted sum
    have hraw_split :
        typeIRawTerm d M a x =
          (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (1 : ℝ) else 0) *
              (Real.log k / k)) -
          (1 / y) * (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (1 : ℝ) else 0) * Real.log k) -
          (chiK d a : ℝ) *
            ((∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
                (Real.log k / k)) -
              (1 / y) *
                (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) * Real.log k)) := by
      unfold typeIRawTerm twistIndicator
      rw [← hNdef, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hchi_mul : (chiK d ((a * k : ℕ) : ZMod d) : ℝ) = (chiK d a : ℝ) * (chiK d k : ℝ) := by
        have hm : chiK d ((a * k : ℕ) : ZMod d) = chiK d a * chiK d k := by
          rw [Nat.cast_mul]; exact map_mul (chiK d) _ _
        exact_mod_cast hm
      have hay : (a : ℝ) / x = 1 / y := by rw [hydef]; field_simp [ha0.ne', hx0.ne']
      rw [hchi_mul, hay]
      by_cases hku : (k : ZMod M) = u
      · have h1 : ((a * k : ℕ) : ZMod M) = 1 := (hak_iff k).mpr hku
        simp only [h1, hku, ↓reduceIte]; ring
      · have h1 : ((a * k : ℕ) : ZMod M) ≠ 1 := mt (hak_iff k).mp hku
        simp only [h1, hku, ↓reduceIte]; ring
    -- Re-index the untwisted sums over `j ∈ range J` where `J = (N - r) / M + 1`
    set J := (N - r) / M + 1 with hJdef
    have hJ3 : 3 ≤ J := by
      have : 2 * M ≤ N - r := by omega
      have hq : 2 ≤ (N - r) / M := (Nat.le_div_iff_mul_le hMpos).mpr (by linarith)
      omega
    have hMJ : M * J = M * ((N - r) / M) + M := by rw [hJdef]; ring
    have hrMJ_gt : N < r + M * J := by
      have := Nat.div_add_mod (N - r) M
      have hmod := Nat.mod_lt (N - r) hMpos
      omega
    have hrMJ_le : r + M * J ≤ N + M := by
      have := Nat.div_add_mod (N - r) M
      omega
    have hfilterAP :
        (Icc 1 N).filter (fun k : ℕ => (k : ZMod M) = u) =
          (Finset.range J).image (fun j => r + M * j) := by
      ext k
      simp only [mem_filter, mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨⟨hk1, hkN⟩, hku⟩
        have hmod : k ≡ r [MOD M] :=
          (ZMod.natCast_eq_natCast_iff k r M).mp (hku.trans hrcast.symm)
        have hge : r ≤ k := by
          by_contra hlt
          have hdiff : r - k < M := by omega
          have hpos : 0 < r - k := by omega
          have hdvd : M ∣ r - k := (Nat.modEq_iff_dvd' (by omega)).mp hmod
          have := Nat.le_of_dvd hpos hdvd
          omega
        have hdvd : M ∣ k - r := (Nat.modEq_iff_dvd' hge).mp hmod.symm
        rcases hdvd with ⟨j, hj⟩
        refine ⟨j, ?_, by omega⟩
        have hMj : M * j ≤ N - r := by omega
        have : j ≤ (N - r) / M := (Nat.le_div_iff_mul_le hMpos).mpr (by linarith)
        omega
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have hjle : j ≤ (N - r) / M := by omega
          have hMj : M * j ≤ N - r := by
            have := Nat.mul_le_mul_left M hjle
            have := Nat.mul_div_le (N - r) M
            omega
          omega
        · push_cast
          rw [hrcast, ZMod.natCast_self, zero_mul, add_zero]
    have hinjAP : Set.InjOn (fun j : ℕ => r + M * j) (Finset.range J : Set ℕ) := by
      intro i _ j _ hij
      dsimp only at hij
      exact Nat.eq_of_mul_eq_mul_left hMpos (by omega)
    have hap1_eq :
        (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (1 : ℝ) else 0) * (Real.log k / k)) =
          ∑ j ∈ range J, Real.log (r + M * j : ℕ) / (r + M * j : ℕ) := by
      have : ∀ k : ℕ, (if (k : ZMod M) = u then (1 : ℝ) else 0) * (Real.log k / k) =
          if (k : ZMod M) = u then Real.log k / k else 0 := fun k => by split_ifs <;> ring
      simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilterAP,
        Finset.sum_image hinjAP]
    have hap2_eq :
        (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (1 : ℝ) else 0) * Real.log k) =
          ∑ j ∈ range J, Real.log (r + M * j : ℕ) := by
      have : ∀ k : ℕ, (if (k : ZMod M) = u then (1 : ℝ) else 0) * Real.log k =
          if (k : ZMod M) = u then Real.log k else 0 := fun k => by split_ifs <;> ring
      simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilterAP,
        Finset.sum_image hinjAP]
    -- Bound each of the 4 error terms cleanly!
    set T := ((r + M * J : ℕ) : ℝ) with hTdef
    have hT_ge_y : y ≤ T := by
      have h1 : ((N + 1 : ℕ) : ℝ) ≤ T := by rw [hTdef]; exact_mod_cast (show N + 1 ≤ r + M * J by omega)
      push_cast at h1; linarith
    have hT_le : T ≤ y + M := by
      have h1 : T ≤ ((N + M : ℕ) : ℝ) := by rw [hTdef]; exact_mod_cast hrMJ_le
      push_cast at h1; linarith
    have hT_pos : 0 < T := by linarith
    have hlogT_le : Real.log T ≤ Real.log (y + M + 1) := Real.log_le_log hT_pos (by linarith)
    -- (1) Untwisted log(k)/k error: compare at T then shift T -> y
    have hE1a :
        |∑ j ∈ range J, Real.log (r + M * j : ℕ) / (r + M * j : ℕ) -
            ((Real.log T) ^ 2 / (2 * M) + apStieltjesConst M r)| ≤
          Real.log (y + M + 1) / y := by
      have hb := ap_log_div_bound (M := M) (r := r) hMpos hJ3
      refine hb.trans ?_
      exact div_le_div₀ hlog_yM_nn hlogT_le hy0 hT_ge_y
    have hE1b :
        |(Real.log T) ^ 2 / (2 * M) - (Real.log y) ^ 2 / (2 * M)| ≤
          Real.log (y + M + 1) / y := by
      by_cases hyT : y = T
      · have h0 : (Real.log T) ^ 2 / (2 * M) - (Real.log y) ^ 2 / (2 * M) = 0 := by
          rw [hyT, sub_self]
        rw [h0, abs_zero]
        exact div_nonneg hlog_yM_nn hy0.le
      · have hlt : y < T := lt_of_le_of_ne hT_ge_y hyT
        have hmvt := mvt_half_log_sq hy3 hlt
        have hnn : 0 ≤ (Real.log T) ^ 2 / (2 * M) - (Real.log y) ^ 2 / (2 * M) := by
          have : Real.log y ≤ Real.log T := Real.log_le_log hy0 hT_ge_y
          have : (Real.log y) ^ 2 ≤ (Real.log T) ^ 2 := by nlinarith
          exact sub_nonneg.mpr (div_le_div_of_nonneg_right this (by positivity))
        rw [abs_of_nonneg hnn]
        have hfac : (Real.log T) ^ 2 / (2 * M) - (Real.log y) ^ 2 / (2 * M) =
            ((Real.log T) ^ 2 - (Real.log y) ^ 2) / (2 * (T - y)) * ((T - y) / M) := by
          have hTy : T - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [hTy, hMR.ne']
        rw [hfac]
        have hTyM : (T - y) / M ≤ 1 := (div_le_one hMR).mpr (by linarith)
        calc ((Real.log T) ^ 2 - (Real.log y) ^ 2) / (2 * (T - y)) * ((T - y) / M)
            ≤ (Real.log y / y) * 1 := by
              refine mul_le_mul hmvt.2 hTyM (div_nonneg (by linarith) hMR.le)
                (div_nonneg hlog_y_nn hy0.le)
          _ = Real.log y / y := mul_one _
          _ ≤ Real.log (y + M + 1) / y := div_le_div_of_nonneg_right hlog_le hy0.le
    -- (2) Untwisted linear log(k)/y error (via `ap_linear_err_bound`)
    have hE2 :
        |(1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ)) - (Real.log y - 1) / M| ≤
          (4 * M + 2) * (Real.log (y + M + 1) + 1) / y :=
      ap_linear_err_bound hMpos hr1 hrM hy3 hT_ge_y hT_le
    -- (3) Twisted log(k)/k and linear log(k)/y errors
    have hlogN1_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (y + M + 1) := by
      refine Real.log_le_log (by positivity) ?_
      push_cast; linarith
    have hE3 :
        |(∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
            (Real.log k / k)) - twistedLogConst d M u| ≤
          2 * (d : ℝ) * M * (Real.log (y + M + 1) / y) := by
      have hb := twisted_log_div_bound hd hcop u (show 3 ≤ N by omega)
      refine hb.trans ?_
      have hdiv : Real.log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log (y + M + 1) / y :=
        div_le_div₀ hlog_yM_nn hlogN1_le hy0 (by push_cast; linarith)
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hE4 :
        |(1 / y) * (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
            Real.log k)| ≤
          2 * (d : ℝ) * M * (Real.log (y + M + 1) / y) := by
      have hb := twisted_log_linear_bound hd hcop u N
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / y)]
      calc 1 / y * |∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
              Real.log k|
          ≤ 1 / y * (2 * (d : ℝ) * M * Real.log (N + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ 1 / y * (2 * (d : ℝ) * M * Real.log (y + M + 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN1_le (by positivity))
              (by positivity)
        _ = 2 * (d : ℝ) * M * (Real.log (y + M + 1) / y) := by ring
    have hchi_le : |(chiK d a : ℝ)| ≤ 1 := abs_chiK_real_le_one d a
    -- Combine all 4 pieces
    have hcomb :
        typeIRawTerm d M a x - typeISmoothTerm d M a x =
          (∑ j ∈ range J, Real.log (r + M * j : ℕ) / (r + M * j : ℕ) -
              ((Real.log T) ^ 2 / (2 * M) + apStieltjesConst M r)) +
          ((Real.log T) ^ 2 / (2 * M) - (Real.log y) ^ 2 / (2 * M)) -
          ((1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ)) - (Real.log y - 1) / M) -
          (chiK d a : ℝ) *
            (((∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
                (Real.log k / k)) - twistedLogConst d M u) -
              (1 / y) * (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
                Real.log k)) := by
      rw [hraw_split, hap1_eq, hap2_eq]
      unfold typeISmoothTerm
      rw [ite_eq_left_iff.mpr (fun h => absurd hca h)]
      rw [← hydef]
      ring
    have htw_comb :
        |(chiK d a : ℝ) *
            (((∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
                (Real.log k / k)) - twistedLogConst d M u) -
              (1 / y) * (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
                Real.log k))| ≤
          4 * (d : ℝ) * M * (Real.log (y + M + 1) / y) := by
      rw [abs_mul]
      calc |(chiK d a : ℝ)| * |_|
          ≤ 1 * (2 * (d : ℝ) * M * (Real.log (y + M + 1) / y) +
              2 * (d : ℝ) * M * (Real.log (y + M + 1) / y)) := by
            refine mul_le_mul hchi_le ((abs_sub _ _).trans (add_le_add hE3 hE4))
              (abs_nonneg _) zero_le_one
        _ = 4 * (d : ℝ) * M * (Real.log (y + M + 1) / y) := by ring
    calc |typeIRawTerm d M a x - typeISmoothTerm d M a x|
        = |(∑ j ∈ range J, Real.log (r + M * j : ℕ) / (r + M * j : ℕ) -
              ((Real.log T) ^ 2 / (2 * M) + apStieltjesConst M r)) +
            ((Real.log T) ^ 2 / (2 * M) - (Real.log y) ^ 2 / (2 * M)) -
            ((1 / y) * (∑ j ∈ range J, Real.log (r + M * j : ℕ)) - (Real.log y - 1) / M) -
            (chiK d a : ℝ) *
              (((∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
                  (Real.log k / k)) - twistedLogConst d M u) -
                (1 / y) * (∑ k ∈ Icc 1 N, (if (k : ZMod M) = u then (chiK d k : ℝ) else 0) *
                  Real.log k))| := by rw [hcomb]
      _ ≤ Real.log (y + M + 1) / y + Real.log (y + M + 1) / y +
            (4 * M + 2) * (Real.log (y + M + 1) + 1) / y +
            4 * (d : ℝ) * M * (Real.log (y + M + 1) / y) := by
          have h12 := (abs_add_le _ _).trans (add_le_add hE1a hE1b)
          have h123 := (abs_sub _ _).trans (add_le_add h12 hE2)
          exact (abs_sub _ _).trans (add_le_add h123 htw_comb)
      _ ≤ (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (y + M + 1) + 1) / y := by
          have hpos1 : 0 ≤ Real.log (y + M + 1) := hlog_yM_nn
          have hmul :
              Real.log (y + M + 1) + Real.log (y + M + 1) +
                (4 * M + 2) * (Real.log (y + M + 1) + 1) +
                4 * (d : ℝ) * M * Real.log (y + M + 1) ≤
              (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (y + M + 1) + 1) := by
            have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have hM0 : (0 : ℝ) ≤ M := hMR.le
            have hdM0 : (0 : ℝ) ≤ (d : ℝ) * M := mul_nonneg hd0 hM0
            have h1 : 4 * (d : ℝ) * M * Real.log (y + M + 1) ≤
                8 * (d : ℝ) * M * (Real.log (y + M + 1) + 1) := by nlinarith
            have h2 : Real.log (y + M + 1) + Real.log (y + M + 1) +
                (4 * M + 2) * (Real.log (y + M + 1) + 1) ≤
                (8 * M + 4) * (Real.log (y + M + 1) + 1) := by nlinarith
            linarith
          have hrewrite :
              Real.log (y + M + 1) / y + Real.log (y + M + 1) / y +
                (4 * M + 2) * (Real.log (y + M + 1) + 1) / y +
                4 * (d : ℝ) * M * (Real.log (y + M + 1) / y) =
              (Real.log (y + M + 1) + Real.log (y + M + 1) +
                (4 * M + 2) * (Real.log (y + M + 1) + 1) +
                4 * (d : ℝ) * M * Real.log (y + M + 1)) / y := by ring
          rw [hrewrite]
          exact div_le_div_of_nonneg_right hmul hy0.le
  · -- Non-coprime case: both `typeIRawTerm` and `typeISmoothTerm` vanish identically!
    have hraw0 : typeIRawTerm d M a x = 0 := by
      unfold typeIRawTerm twistIndicator
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : ((a * k : ℕ) : ZMod M) ≠ 1 := by
        intro heq
        have hunit : IsUnit (a : ZMod M) :=
          isUnit_iff_exists_inv.mpr ⟨(k : ZMod M), by simpa [Nat.cast_mul] using heq⟩
        exact hca ((ZMod.isUnit_iff_coprime a M).mp hunit).symm
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      ring
    have hsm0 : typeISmoothTerm d M a x = 0 := by unfold typeISmoothTerm; simp [hca]
    rw [hraw0, hsm0, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hy0.le

/-- **Theorem 2: Elementary `O(x^{-1/2} log x)` decay of `primalSmall + primalTypeIErr`** — places
all primal terms directly inside `Gear.PrimeErrorCut.decaySubmodule α` for every `α < 1/2`. -/
theorem primalSmall_add_typeIErr_mem_decaySubmodule
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d % 8 = 7) (hcop : M.Coprime d)
    {α : ℝ} (hα : α < 1 / 2) :
    (fun x => primalSmall d M x + primalTypeIErr d M x) ∈ decaySubmodule α := by
  set ε : ℝ := (1 / 2 - α) / 2 with hεdef
  have hε : 0 < ε := by linarith
  set K : ℝ := 8 * (d : ℝ) * M + 8 * M + 6 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set C : ℝ := K * (2 / ε + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  -- Threshold x ≥ max ((3M + 4)^2) ((M + 1)^2) ensures y = x/a ≥ 3M + 4 for all a ≤ √x
  set X0 : ℝ := max ((3 * (M : ℝ) + 4) ^ 2) ((M : ℝ) + 2) ^ 2 with hX0def
  filter_upwards [Ici_mem_atTop (max X0 4)] with x hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hsqx_ge : (3 * (M : ℝ) + 4) ≤ √x := by
    have h1 : (3 * (M : ℝ) + 4) ^ 2 ≤ x := by
      have hX0le : X0 ≤ x := le_trans (le_max_left _ _) hx
      have hM : (3 * (M : ℝ) + 4) ^ 2 ≤ X0 := by
        have hpos : (0 : ℝ) ≤ 3 * M + 4 := by positivity
        have hge : 3 * (M : ℝ) + 4 ≤ max ((3 * (M : ℝ) + 4) ^ 2) ((M : ℝ) + 2) := by
          refine le_trans ?_ (le_max_left _ _)
          nlinarith
        rw [hX0def]
        exact pow_le_pow_left₀ hpos hge 2
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hxM : (M : ℝ) + 1 ≤ x := by
    have : (M : ℝ) + 1 ≤ 3 * (M : ℝ) + 4 := by linarith
    have : √x ≤ x := sqrt_le_self_of_one_le (by linarith)
    linarith
  -- 1. Bound `|primalSmall d M x| ≤ 2 * (log x + 1) / √x`
  have hsmall : |primalSmall d M x| ≤ 2 * (Real.log (2 * x) + 1) / √x := by
    unfold primalSmall
    rw [abs_div, abs_neg, abs_of_pos hx0]
    have hsum :
        |∑ n ∈ Icc 1 ⌊√x⌋₊, lambdaClass d M n| ≤ 2 * √x * Real.log (2 * x) := by
      calc |∑ n ∈ Icc 1 ⌊√x⌋₊, lambdaClass d M n|
          ≤ ∑ n ∈ Icc 1 ⌊√x⌋₊, |lambdaClass d M n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Icc 1 ⌊√x⌋₊, (2 * Real.log (2 * x)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [lambdaClass_eq_twistIndicator_mul, abs_mul]
            have htw : |twistIndicator d M n| ≤ 2 := by
              unfold twistIndicator
              have hchi : |(chiK d n : ℝ)| ≤ 1 := abs_chiK_real_le_one d n
              split_ifs
              · rw [one_mul]; exact (abs_sub _ _).trans (by linarith [abs_one (α := ℝ)])
              · simp
            have hlam_nn : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
            have hlam_le : vonMangoldt n ≤ Real.log (2 * x) := by
              refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
              have hnle : (n : ℝ) ≤ √x :=
                le_trans (by exact_mod_cast (mem_Icc.mp hn).2) (Nat.floor_le (Real.sqrt_nonneg x))
              have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
              have hsqle : √x ≤ x := sqrt_le_self_of_one_le (by linarith)
              exact Real.log_le_log hn0 (by linarith)
            rw [abs_of_nonneg hlam_nn]
            exact mul_le_mul htw hlam_le hlam_nn (by norm_num)
        _ = ((⌊√x⌋₊ : ℕ) : ℝ) * (2 * Real.log (2 * x)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ √x * (2 * Real.log (2 * x)) := by
            refine mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg x)) ?_
            exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
        _ = 2 * √x * Real.log (2 * x) := by ring
    calc |∑ n ∈ Icc 1 ⌊√x⌋₊, lambdaClass d M n| / x
        ≤ (2 * √x * Real.log (2 * x)) / x := div_le_div_of_nonneg_right hsum hx0.le
      _ = 2 * Real.log (2 * x) / √x := by
          have hsq0 : √x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
          field_simp [hsq0, hx0.ne']
          rw [Real.sq_sqrt hx0.le]
      _ ≤ 2 * (Real.log (2 * x) + 1) / √x := by
          exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)
  -- 2. Bound `|primalTypeIErr d M x| ≤ (8 d M + 8 M + 4) * (log(2x) + 1) / √x`
  have htypeI :
      |primalTypeIErr d M x| ≤
        (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / √x := by
    unfold primalTypeIErr primalTypeIRaw primalTypeIMain
    rw [← Finset.sum_sub_distrib]
    have hsum :
        |∑ a ∈ Icc 1 ⌊√x⌋₊,
            ((moebius a : ℝ) / a * typeIRawTerm d M a x - (moebius a : ℝ) / a * typeISmoothTerm d M a x)| ≤
          ∑ _a ∈ Icc 1 ⌊√x⌋₊,
            (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / x := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have ha_le : (a : ℝ) ≤ √x :=
        le_trans (by exact_mod_cast (mem_Icc.mp ha).2) (Nat.floor_le (Real.sqrt_nonneg x))
      have hy_ge : 3 * (M : ℝ) + 4 ≤ x / (a : ℝ) := by
        have h1 : √x ≤ x / (a : ℝ) := by
          rw [le_div_iff₀ ha0]
          calc √x * a ≤ √x * √x := mul_le_mul_of_nonneg_left ha_le (Real.sqrt_nonneg x)
            _ = x := Real.mul_self_sqrt hx0.le
        linarith
      have hmu : |(moebius a : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
      have hterm := abs_typeI_err_at_a hd hcop ha1 hy_ge
      have hlog_2x : Real.log (x / (a : ℝ) + M + 1) ≤ Real.log (2 * x) := by
        refine Real.log_le_log (by positivity) ?_
        have hxa : x / (a : ℝ) ≤ x := div_le_self hx0.le (by exact_mod_cast ha1)
        linarith
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos ha0]
      calc |(moebius a : ℝ)| / a * |typeIRawTerm d M a x - typeISmoothTerm d M a x|
          ≤ 1 / a * ((8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (x / a + M + 1) + 1) / (x / a)) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hmu ha0.le) hterm (abs_nonneg _)
              (by positivity)
        _ = (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (x / a + M + 1) + 1) / x := by
            field_simp [ha0.ne', hx0.ne']
        _ ≤ (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / x := by
            refine div_le_div_of_nonneg_right ?_ hx0.le
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine hsum.trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hfl : ((⌊√x⌋₊ : ℕ) : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
    have hnn : 0 ≤ (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / x := by
      have : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      positivity
    calc ((⌊√x⌋₊ : ℕ) : ℝ) * ((8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / x)
        ≤ √x * ((8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / x) :=
          mul_le_mul_of_nonneg_right hfl hnn
      _ = (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / √x := by
          have hsq0 : √x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
          field_simp [hsq0, hx0.ne']
          rw [Real.sq_sqrt hx0.le]
  -- 3. Combine and convert `(log(2x) + 1) / √x` into `C * x ^ (-α)` via `Real.log_le_rpow_div`
  have hlog_rpow : Real.log (2 * x) + 1 ≤ (2 / ε + 1) * x ^ ε := by
    have h2x : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlr := Real.log_le_rpow_div hx0.le hε
    have hxε : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
    calc Real.log (2 * x) + 1 ≤ 2 * (x ^ ε / ε) + 1 := by linarith
      _ = (2 / ε) * x ^ ε + 1 := by ring
      _ ≤ (2 / ε) * x ^ ε + 1 * x ^ ε := by linarith
      _ = (2 / ε + 1) * x ^ ε := by ring
  calc |primalSmall d M x + primalTypeIErr d M x|
      ≤ |primalSmall d M x| + |primalTypeIErr d M x| := abs_add_le _ _
    _ ≤ 2 * (Real.log (2 * x) + 1) / √x +
          (8 * (d : ℝ) * M + 8 * M + 4) * (Real.log (2 * x) + 1) / √x :=
        add_le_add hsmall htypeI
    _ = K * (Real.log (2 * x) + 1) / √x := by rw [hKdef]; ring
    _ ≤ K * ((2 / ε + 1) * x ^ ε) / √x := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_rpow hK0)
          (Real.sqrt_nonneg x)
    _ = C * (x ^ ε * x ^ (-(1 / 2 : ℝ))) := by
        rw [hCdef, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hx0.le]; ring
    _ = C * x ^ (ε - 1 / 2) := by
        rw [← Real.rpow_add hx0]; ring_nf
    _ ≤ C * x ^ (-α) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hεdef])

/-! ## 6. `Ch1_SeamCohomology.ReducedH` Identity & Final GRH/RH Reduction -/

/-- **Theorem 3 (`Ch1_SeamCohomology` Quotient Equivalence)**: modulo `decaySubmodule α` (`α < 1/2`),
the SeamCohomology residue of `primeError d M` equals the negative residue of `dualBilinearSeam d M`. -/
theorem seamResidue_primeError_eq_neg_dualBilinear
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d % 8 = 7) (hcop : M.Coprime d)
    {α : ℝ} (hα : α < 1 / 2) :
    seamResidue (decaySubmodule α) (primeError d M) =
      -seamResidue (decaySubmodule α) (dualBilinearSeam d M) := by
  have hmem_primal := primalSmall_add_typeIErr_mem_decaySubmodule d M hd hcop hα
  have hmem_sum :
      (fun x => primeError d M x + dualBilinearSeam d M x) ∈ decaySubmodule α := by
    obtain ⟨C, hC, hbd⟩ := hmem_primal
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbd, Ici_mem_atTop (1 : ℝ)] with x hx hx1
    have hdec := vaughan_selfDual_primeError_decomp d M x hx1
    have heq : primeError d M x + dualBilinearSeam d M x =
        primalSmall d M x + primalTypeIErr d M x := by linarith
    rw [heq]
    exact hx
  have hzero :
      seamResidue (decaySubmodule α) (primeError d M + dualBilinearSeam d M) = 0 :=
    (seamResidue_eq_zero_iff_mem (decaySubmodule α) _).mpr hmem_sum
  have hadd :
      seamResidue (decaySubmodule α) (primeError d M + dualBilinearSeam d M) =
        seamResidue (decaySubmodule α) (primeError d M) +
          seamResidue (decaySubmodule α) (dualBilinearSeam d M) := by
    unfold seamResidue cls
    rw [map_add, map_add]
  rw [hadd] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- **Final Theta-Lift-Free Single Replacement Target (`star_inequality` replacement)**:
one-sided `O(x^{-α})` decay (`α < 1/2`) of the signed self-dual primal–dual bilinear pairing
`-dualBilinearSeam d M x` over the hyperbola `a, b ≤ √x`, `a b ≤ x`. -/
def BilinearSeamOneSidedBound : Prop :=
  ∀ (M : ℕ) [NeZero M] (d : Nat.Primes),
    d.1 % 8 = 7 → M.Coprime d.1 → ∀ α : ℝ, α < 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, -dualBilinearSeam d.1 M x ≤ C * x ^ (-α)

/-- **Theorem 4 (`BilinearSeamOneSidedBound → PrimeErrorSeamCut`)**: closes the 2-hop cut
`Gear.PrimeErrorCut.PrimeErrorSeamCut` directly from the self-dual bilinear seam bound. -/
theorem primeErrorSeamCut_of_bilinearSeamBound (h : BilinearSeamOneSidedBound) :
    PrimeErrorSeamCut := by
  intro M _ d hd hcop α hα
  have : Fact d.1.Prime := ⟨d.2⟩
  rw [throughZeroGear_primeErrorRemHom_iff]
  obtain ⟨C₁, hC₁, hdual⟩ := h M d hd hcop α hα
  obtain ⟨C₂, hC₂, hprim⟩ := primalSmall_add_typeIErr_mem_decaySubmodule d.1 M hd hcop hα
  refine ⟨C₂ + C₁, add_nonneg hC₂ hC₁, ?_⟩
  filter_upwards [hprim, hdual, Ici_mem_atTop (1 : ℝ)] with x hpx hdx hx1
  have hdec := vaughan_selfDual_primeError_decomp d.1 M x hx1
  have hp_le : primalSmall d.1 M x + primalTypeIErr d.1 M x ≤ C₂ * x ^ (-α) :=
    (le_abs_self _).trans hpx
  linarith

/-- **Theorem 5 (Theta-lift-free GRH from `BilinearSeamOneSidedBound`)**: zero dependency on
`Lib.Weil`, `Lib.Shimura`, `Lib.PadicHodge`, `Lib.CM`, or `New.Data`. -/
theorem grh_of_bilinearSeamBound (h : BilinearSeamOneSidedBound) :
    DirichletLNonvanishingRightOfHalf :=
  grh_of_primeErrorSeamCut (primeErrorSeamCut_of_bilinearSeamBound h)

theorem dirichletLZerosOnLine_of_bilinearSeamBound (h : BilinearSeamOneSidedBound) :
    DirichletLZerosOnLine :=
  dirichletLZerosOnLine_of_primeErrorSeamCut (primeErrorSeamCut_of_bilinearSeamBound h)

theorem riemannZetaZerosOnLine_of_bilinearSeamBound (h : BilinearSeamOneSidedBound) :
    RiemannZetaZerosOnLine :=
  riemannZetaZerosOnLine_of_primeErrorSeamCut (primeErrorSeamCut_of_bilinearSeamBound h)

theorem riemannHypothesis_of_bilinearSeamBound (h : BilinearSeamOneSidedBound) :
    RiemannHypothesis :=
  riemannHypothesis_of_primeErrorSeamCut (primeErrorSeamCut_of_bilinearSeamBound h)

end Gear.PrimalDualSeam
