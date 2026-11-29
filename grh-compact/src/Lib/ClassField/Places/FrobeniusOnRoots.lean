import Lib.ClassField.Places.PadicDecomposition

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Frobenius of Q_ℓ raises prime-to-ℓ roots of unity to powers of ℓ. -/


variable {ℓ} [Fact ℓ.Prime] {φ : Gp ℓ} {q M z}

lemma isUniformiser_ell : IsUniformiser (intQpBar ℓ) (Units.mk0 (ℓ : ℚ_[ℓ]) NeZero.out).1 := (by
  simpa [valuation_intQpBar_le_iff, norm_p_eq_inv] using ·.norm_lt_pow_iff_norm_le_pow_sub_one 0)

lemma valuation_natCast_eq_one : ¬ℓ ∣ M → intQpBar ℓ M = 1 := by
  erw [eq_iff_le_not_lt, valuation_intQpBar_lt_one_iff, PadicAlgCl.norm_extends _ M]; simp

lemma apply_eq_pow_of_isFrob (hφ : IsFrob (intQpBar ℓ) q φ) (hM : ¬ℓ ∣ M) : z ^ M = 1 → φ z = z ^
  q := by cases M; aesop; apply cycCharMod_eq_iff.1 (hφ.cycCharMod_eq (valuation_natCast_eq_one hM))

