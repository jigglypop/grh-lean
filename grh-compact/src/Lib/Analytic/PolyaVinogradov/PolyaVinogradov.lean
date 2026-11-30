import Lib.General.NumberTheory.ZeroSymmetry
import Gear.SieveOperator
import Gear.CyclicCalculus

/-! Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character.
It is proved here for initial intervals only, with the explicit bound 2√q(1+log q) for any
non-principal character. The bound is obtained by sieving the inducing primitive character over
divisors via `Gear.SieveOperator` and bounding the exponential sum via `Gear.CyclicCalculus`.
Source: Pólya 1918, Vinogradov 1918; Davenport, Multiplicative Number Theory;
Montgomery–Vaughan Thm 9.18.

This file: Pólya–Vinogradov inequality for non-principal characters; modulus of primitive Gauss
sums. -/

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat
open Gear.SieveOperator Gear.CyclicCalculus

attribute [simp] Real.log_mul log_div log_rpow log_sqrt norm_le_one ne pos
  norm_cpow_eq_rpow_re_of_pos


variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The Gauss sum of a primitive character mod q has absolute value √q. -/
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ stdAddChar‖ = √q := by
  simpa [funext hχ.fourierTransform_eq_inv_mul_gaussSum, dft_mul_const, dft_comp_neg,
    fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift, ← star_gaussSum_eq] using
    congr(√‖$(dft_dft χ) (-1)‖)

/-- Pólya–Vinogradov inequality: |∑_{1 ≤ v ≤ X} χ(v)| ≤ 2√q (1 + log q) via `Gear.SieveOperator`
and `Gear.CyclicCalculus`. -/
lemma polya_vinogradov (h : χ ≠ 1) (X : ℕ) : ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + .log q) := by
  let ⟨M, ⟨r, hr⟩, ψ, _, hψ, E⟩ := exists_isPrimitive_changeLevel_eq χ
  rw [sum_gearCharacterSieve_Ioc hr E X]
  grw [norm_sum_le, sum_le_card_nsmul _ _ (√M * (1 + .log q)) fun d _ ↦ ?_, nsmul_eq_mul,
    card_divisors_le_two_mul_real_sqrt r]
  · rw [hr, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg M)]; ring_nf; rfl
  let f (n : ℕ) := √M * M / 2 * ((↑n)⁻¹ + (↑(M - n))⁻¹)
  rw [zsmul_eq_mul, norm_mul, norm_intCast, norm_mul]
  grw [show (|(μ d : ℤ)| : ℝ) ≤ 1 by exact_mod_cast abs_moebius_le_one, norm_le_one,
    ← dft.symm_apply_apply ψ]
  simp only [one_mul]
  simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum, @sum_comm _ _ ℕ,
    ← sum_smul, hψ.fourierTransform_eq_inv_mul_gaussSum]
  grw [norm_smul, ← sum_erase _ (a := 0) (by simp [map_zero', ψ.level_one'.mt (by grind)]),
    norm_sum_le_of_le _ (n := (f ·.val)) fun k hk ↦ ?_, ← sum_image (val_injective M).injOn,
    (by grind : image _ _ ⊆ range (M + 1)), ← le_of_dvd _ ⟨r, hr⟩, ← harmonic_le_one_add_log]
  iterate 3 simp [harmonic, field, sum_range_succ', two_mul, f, ↓sum_flip (·⁻¹ : ℕ → ℝ), ← mul_sum]
  simp_all [norm_gaussSum_of_isPrimitive]
  obtain ⟨x, hx0, hxM, hx1⟩ : ∃ x > (0 : ℝ), (k.val : ℝ) = M * x ∧ 0 < 1 - x :=
    ⟨k.val / M, by simp [field, val_lt, -natCast_val, *]⟩
  rw [show (stdAddChar k : ℂ) = Complex.exp (2 * π * I * x) by
    rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp]; congr 1
    rw [hxM, mul_div_cancel_left₀ x (by exact_mod_cast NeZero.ne M)]; push_cast; ring]
  grw [norm_coSum_geom_unitCircle_le hx0 hx1 (X / d), norm_le_one]
  rw [show 1 / (2 * x * (1 - x)) = (M : ℝ) / 2 * ((k.val : ℝ)⁻¹ + ((M - k.val : ℕ) : ℝ)⁻¹) by
    rw [Nat.cast_sub (ZMod.val_lt k).le, hxM]
    field_simp [hx0.ne', hx1.ne', (by exact_mod_cast NeZero.pos M : (0 : ℝ) < M).ne']; ring]
  simp [f, field, -natCast_val]
