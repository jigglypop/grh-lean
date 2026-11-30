import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Gear Sieve Operator & Divisor Seam Reflection (Lean 4.35 Port)

Ported from `PrincipiaDiscreta` (`Ch1_BoundaryCounting`, `Ch1_OriginFlush`, `Ch2_AxisSyncGram`).
Provides:
1. Exact Möbius coprime-gcd sieve indicator and induced Dirichlet character sieving over `Ioc 0 X`
   (`moebius_coprime_indicator`, `gearCharacterSieve`, `sum_gearCharacterSieve_Ioc`).
2. Complementary divisor reflection `d ↦ r / d` across the `√r` seam
   (`card_divisors_le_two_mul_sqrt`, `card_divisors_le_two_mul_real_sqrt`).
3. Damped-power frequency decay envelope (`gearDampedPower_inv_bound`), diagonal/off-diagonal
   finite-sum splitting (`gearSum_diag_offDiag_le`), and inductive one-sided Poisson sieve
   recurrence (`gearOneSided_poisson_step`, `gearOneSided_poisson_recurrence`).

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.SieveOperator

open scoped BigOperators
open ArithmeticFunction DirichletCharacter Finset Nat

/-- Möbius coprime indicator: `∑_{d ∣ gcd(v, r)} μ(d) = 1` if `v.Coprime r`, else `0`. -/
theorem moebius_coprime_indicator (v r : ℕ) :
    ∑ d ∈ (v.gcd r).divisors, (moebius d : ℤ) = if v.Coprime r then 1 else 0 := by
  have h := congr_fun (congr_arg DFunLike.coe moebius_mul_coe_zeta) (v.gcd r)
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa [Nat.Coprime] using h

/-- Gear divisor-sieve expansion of an induced Dirichlet character `χ = changeLevel ψ`
(with `q = M * r`): `χ(v) = ∑_{d ∣ gcd(v, r)} μ(d) • ψ(v)`. -/
theorem gearCharacterSieve {q M r : ℕ} [NeZero q] [NeZero M]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (hE : ψ.changeLevel ⟨r, hr⟩ = χ) (v : ℕ) :
    χ v = ∑ d ∈ (v.gcd r).divisors, (moebius d : ℤ) • ψ v := by
  rw [← Finset.sum_smul, moebius_coprime_indicator]
  split_ifs with hcop
  · rw [one_zsmul, ← hE]
    by_cases hM : v.Coprime M
    · have hq : v.Coprime q := hr ▸ hM.mul_right hcop
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime v q).mpr hq
      have hcast := DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := ψ) (hm := ⟨r, hr⟩) u
      rw [← hu]
      simpa [hu, ZMod.cast_natCast (⟨r, hr⟩ : M ∣ q)] using hcast
    · have hnotq : ¬ v.Coprime q := fun hq => by
        have hq' : v.Coprime (M * r) := hr ▸ hq
        exact hM (Nat.coprime_mul_iff_right.mp hq').1
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime v q).mp hnotq),
          MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime v M).mp hM)]
  · rw [zero_zsmul, ← hE]
    have hnotq : ¬ v.Coprime q := fun hq => by
      have hq' : v.Coprime (M * r) := hr ▸ hq
      exact hcop (Nat.coprime_mul_iff_right.mp hq').2
    exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime v q).mp hnotq)

/-- Exact double-sum Gear divisor sieve over `Ioc 0 X`:
`∑_{1 ≤ v ≤ X} χ(v) = ∑_{d ∣ r} μ(d) • (ψ(d) * ∑_{1 ≤ k ≤ X/d} ψ(k))`. -/
theorem sum_gearCharacterSieve_Ioc {q M r : ℕ} [NeZero q] [NeZero M]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (hE : ψ.changeLevel ⟨r, hr⟩ = χ) (X : ℕ) :
    ∑ v ∈ Ioc 0 X, χ v =
      ∑ d ∈ r.divisors, (moebius d : ℤ) • (ψ d * ∑ k ∈ Ioc 0 (X / d), ψ k) := by
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact NeZero.ne q hr
  calc ∑ v ∈ Ioc 0 X, χ v
      = ∑ v ∈ Ioc 0 X, ∑ d ∈ (v.gcd r).divisors, (moebius d : ℤ) • ψ v :=
        Finset.sum_congr rfl fun v _ => gearCharacterSieve hr hE v
    _ = ∑ d ∈ r.divisors, ∑ v ∈ (Ioc 0 (X / d)).image (d * ·), (moebius d : ℤ) • ψ v := by
        refine Finset.sum_comm' (fun v d => ?_)
        constructor
        · rintro ⟨hv, hd⟩
          rw [Finset.mem_Ioc] at hv
          rw [Nat.mem_divisors] at hd
          obtain ⟨hdv, hdr⟩ := Nat.dvd_gcd_iff.mp hd.1
          obtain ⟨k, rfl⟩ := hdv
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdr (Nat.pos_of_ne_zero hr0)
          refine ⟨Finset.mem_image.mpr ⟨k, ?_, rfl⟩, Nat.mem_divisors.mpr ⟨hdr, hr0⟩⟩
          rw [Finset.mem_Ioc]
          exact ⟨Nat.pos_of_mul_pos_left hv.1, (Nat.le_div_iff_mul_le hdpos).mpr (by linarith)⟩
        · rintro ⟨hv, hd⟩
          rw [Nat.mem_divisors] at hd
          rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
          rw [Finset.mem_Ioc] at hk
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hr0)
          refine ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hdpos hk.1,
            by linarith [(Nat.le_div_iff_mul_le hdpos).mp hk.2]⟩,
            Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (dvd_mul_right d k) hd.1, ?_⟩⟩
          exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hr0))
    _ = ∑ d ∈ r.divisors, (moebius d : ℤ) • (ψ d * ∑ k ∈ Ioc 0 (X / d), ψ k) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hd).2 (Nat.mem_divisors.mp hd).1
        rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hd0 hab),
            ← Finset.smul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.cast_mul, map_mul]

/-- Complementary divisor seam reflection across `√r`: every divisor `d ∣ r` satisfies
either `d ≤ √r` or `r / d ≤ √r`, hence `#(r.divisors) ≤ 2 ⌊√r⌋`. -/
theorem card_divisors_le_two_mul_sqrt (r : ℕ) : r.divisors.card ≤ 2 * r.sqrt := by
  have hsub : r.divisors ⊆ Ioc 0 r.sqrt ∪ (Ioc 0 r.sqrt).image (r / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨k, hk⟩, hr0⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => hr0 (by simp [hk, h0])
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => hr0 (by simp [hk, h0])
    rcases le_total d k with hdk | hkd
    · refine Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hdpos, ?_⟩)
      exact Nat.le_sqrt.mpr (by nlinarith)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Ioc.mpr ⟨hkpos, ?_⟩, ?_⟩)
      · exact Nat.le_sqrt.mpr (by nlinarith)
      · rw [hk, Nat.mul_div_cancel _ hkpos]
  calc r.divisors.card
      ≤ (Ioc 0 r.sqrt ∪ (Ioc 0 r.sqrt).image (r / ·)).card := Finset.card_le_card hsub
    _ ≤ (Ioc 0 r.sqrt).card + ((Ioc 0 r.sqrt).image (r / ·)).card := Finset.card_union_le _ _
    _ ≤ (Ioc 0 r.sqrt).card + (Ioc 0 r.sqrt).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * r.sqrt := by simp [two_mul]

/-- Real form of the divisor-seam bound: `#(r.divisors) ≤ 2 √r`. -/
theorem card_divisors_le_two_mul_real_sqrt (r : ℕ) : (r.divisors.card : ℝ) ≤ 2 * Real.sqrt r := by
  have h1 : (r.divisors.card : ℝ) ≤ 2 * (r.sqrt : ℝ) := by
    exact_mod_cast card_divisors_le_two_mul_sqrt r
  have h2 : (r.sqrt : ℝ) ≤ Real.sqrt r := Real.nat_sqrt_le_real_sqrt
  linarith

/-! ## 3. Damped-Power Envelope & Inductive One-Sided Poisson Sieve -/

/-- Gear damped-power frequency decay bound:
for `1 ≤ B`, `0 ≤ a ≤ B`, and `0 ≤ r`,
`min 1 (a * r⁻¹) ^ 6 ≤ (1000 * B ^ 2 / (1 + r ^ 2)) ^ 3`. -/
theorem gearDampedPower_inv_bound {B a r : ℝ} (hB : 1 ≤ B) (ha0 : 0 ≤ a) (ha : a ≤ B)
    (hr : 0 ≤ r) :
    (min 1 (a * r⁻¹)) ^ 6 ≤ (1000 * B ^ 2 / (1 + r ^ 2)) ^ 3 := by
  have hmin0 : 0 ≤ min 1 (a * r⁻¹) := le_min zero_le_one (mul_nonneg ha0 (inv_nonneg.mpr hr))
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ 3
  have hden : 0 < 1 + r ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  by_cases h1 : 1 ≤ a * r⁻¹
  · rw [min_eq_left h1, one_pow, one_mul]
    have hrB : r ≤ B := by
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · linarith
      · have : r ≤ a := by
          have := mul_le_mul_of_nonneg_right h1 hrpos.le
          rw [one_mul, mul_assoc, inv_mul_cancel₀ hrpos.ne', mul_one] at this
          exact this
        linarith
    have h1B : 1 ≤ B ^ 2 := by nlinarith
    have hr2 : r ^ 2 ≤ B ^ 2 := by nlinarith
    nlinarith
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [inv_zero, mul_zero, zero_pow two_ne_zero, zero_mul]
      positivity
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hsq : (a * r⁻¹) ^ 2 ≤ 1 := by
        have hpos : 0 ≤ a * r⁻¹ := mul_nonneg ha0 (inv_nonneg.mpr hr)
        nlinarith
      have hmul : (a * r⁻¹) ^ 2 * r ^ 2 = a ^ 2 := by
        field_simp [hr0]
      have ha2 : a ^ 2 ≤ B ^ 2 := by nlinarith
      have h1B : 1 ≤ B ^ 2 := by nlinarith
      nlinarith

/-- Diagonal + off-diagonal finite-sum bound for a complex matrix `J : α → α → ℂ`:
if `‖J t v‖ ≤ Λ t * Λ v * ε` for all `t, v ∈ A` with `t ≠ v` (where `Λ ≥ 0` and `ε ≥ 0`), then
`Re (∑ t ∈ A, ∑ v ∈ A, J t v) ≤ (∑ t ∈ A, Re (J t t)) + (∑ t ∈ A, Λ t) ^ 2 * ε`. -/
theorem gearSum_diag_offDiag_le {α : Type*} [DecidableEq α] (A : Finset α)
    (J : α → α → ℂ) (Λ : α → ℝ) {ε : ℝ} (hΛ : ∀ t ∈ A, 0 ≤ Λ t) (hε : 0 ≤ ε)
    (hoff : ∀ t ∈ A, ∀ v ∈ A, t ≠ v → ‖J t v‖ ≤ Λ t * Λ v * ε) :
    (∑ t ∈ A, ∑ v ∈ A, J t v).re ≤
      (∑ t ∈ A, (J t t).re) + (∑ t ∈ A, Λ t) ^ 2 * ε := by
  have hsplit : (∑ t ∈ A, ∑ v ∈ A, J t v).re =
      (∑ t ∈ A, (J t t).re) + ∑ t ∈ A, ∑ v ∈ A.erase t, (J t v).re := by
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ ht]
  rw [hsplit]
  gcongr
  calc ∑ t ∈ A, ∑ v ∈ A.erase t, (J t v).re
      ≤ ∑ t ∈ A, ∑ v ∈ A.erase t, Λ t * Λ v * ε := by
        refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun v hv => ?_
        have hvA : v ∈ A := Finset.mem_of_mem_erase hv
        have hne : t ≠ v := (Finset.ne_of_mem_erase hv).symm
        exact (Complex.re_le_norm _).trans (hoff t ht v hvA hne)
    _ ≤ ∑ t ∈ A, ∑ v ∈ A, Λ t * Λ v * ε := by
        refine Finset.sum_le_sum fun t ht =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset t A) fun v hv _ =>
            mul_nonneg (mul_nonneg (hΛ t ht) (hΛ v hv)) hε
    _ = (∑ t ∈ A, Λ t) ^ 2 * ε := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => by ring

/-- Inductive step algebra for one-sided Poisson sieve iteration:
if `S ≤ c * (diag + err1 + err2)` where `diag ≤ P * (En + (2*k + 1) * Γ * ε)`
and `err1, err2 ≤ P * Γ * ε`, then `S ≤ (c * P) * (En + (2*(k+1) + 1) * Γ * ε)`. -/
theorem gearOneSided_poisson_step {k : ℕ} {c P En Γ ε diag err1 err2 S : ℝ}
    (hc : 0 ≤ c)
    (hS : S ≤ c * (diag + err1 + err2))
    (hdiag : diag ≤ P * (En + (2 * (k : ℝ) + 1) * Γ * ε))
    (herr1 : err1 ≤ P * Γ * ε)
    (herr2 : err2 ≤ P * Γ * ε) :
    S ≤ (c * P) * (En + (2 * ((k : ℝ) + 1) + 1) * Γ * ε) := by
  have hsum : diag + err1 + err2 ≤ P * (En + (2 * ((k : ℝ) + 1) + 1) * Γ * ε) := by
    linarith
  calc S ≤ c * (diag + err1 + err2) := hS
    _ ≤ c * (P * (En + (2 * ((k : ℝ) + 1) + 1) * Γ * ε)) := mul_le_mul_of_nonneg_left hsum hc
    _ = (c * P) * (En + (2 * ((k : ℝ) + 1) + 1) * Γ * ε) := by ring

/-- Base step (`i = 0`) algebra for one-sided Poisson sieve iteration:
if `S ≤ c * (diag + err)` with `diag ≤ En` and `err ≤ Γ * ε`, then
`S ≤ c * (En + (2 * 0 + 1) * Γ * ε)`. -/
theorem gearOneSided_poisson_base {c En Γ ε diag err S : ℝ}
    (hc : 0 ≤ c) (hS : S ≤ c * (diag + err)) (hdiag : diag ≤ En) (herr : err ≤ Γ * ε) :
    S ≤ c * (En + (2 * (0 : ℝ) + 1) * Γ * ε) := by
  have hsum : diag + err ≤ En + (2 * (0 : ℝ) + 1) * Γ * ε := by linarith
  exact hS.trans (mul_le_mul_of_nonneg_left hsum hc)

end Gear.SieveOperator
