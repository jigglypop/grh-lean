import Lib.ClassField.GaloisCohomology.SylowReduction

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Structure of tame inertia: acts through roots of uniformiser, Frobenius acts by q. -/


open Polynomial IsSepClosed MulAction Subgroup Set QuotientGroup Finset
variable {Γ k Ω} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A :
  ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.1) {s} (hs : s ∈ inertiaGroup Γ A) {n : ℕ}
  (hn : A.valuation n = 1) {y} (hy : y ^ n = algebraMap k Ω π)

section

include hs

lemma valuation_smul_div_sub_one_lt_one {w} (v : A w = 1) : A (s • w / w - 1) < 1 := by
  simpa [*, div_sub_one, ← A.valuation.zero_iff] using hs.2 w

include hn

/-- Let s lie in the inertia group of A and let n be a unit of A. If w^n is a unit of A fixed by
s, then s·w / w = 1. -/
lemma inertia_fixes_root_of_unit {w u} (r : w ^ n = u) (v : A.valuation u = 1) (e : s • u = u) :
  s • w = w := eq_of_div_eq_one (by apply eq_of_val_sub_lt_one hn <;> aesop (add simp [div_pow,
  valuation_smul_div_sub_one_lt_one]))

include hy

omit hs in
lemma ne_zero_of_tame_root : y ≠ 0 ∧ NeZero n := by
  cases n <;> grind [NeZero, map_eq_zero, Units, zero_ne_one]

lemma smul_root_eq_ratio_mul {b} (hb : b ^ n = algebraMap k Ω π) : s • b = s • y / y * b := by
  grind [inertia_fixes_root_of_unit hs hn (div_pow y b n), smul_mul', → ne_zero_of_tame_root,
    smul_one, pow_ne_zero]

end

include hπ
variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

lemma IsLocalGalois.exists_valuation_pow_inertia_index (_ : y ≠ 0) : ∃ d : ℤ,
  A y ^ (stabilizer (inertiaGroup Γ A) y).index = valuationVia k A π ^
  d := have ⟨⟨c, e⟩, h⟩ := exists_val_eq_pow_index (Γ := inertiaGroup Γ A) (·.2.1) y
  h ▸ (G.exists_ordRat_eq_intCast (x :=
    .mk0 c (by simpa [·, valuationVia, *] using h.ge)) (DiscreteUnits.ext <| e ⟨·, ·⟩)).imp fun d ↦
    by simpa using! (hπ.val_pow_eq_iff_mul_ordRat G 1 _).2

/-- Over a local field with uniformiser π, let x^n have the valuation of π and let the inertia
orbit of x lie in a set T of at most n elements. Then every y in T is in that orbit. -/
lemma exists_inertia_smul_eq_of_orbit_subset {x y T n} (hn : #T ≤ n) (hx : valuationVia k A π =
  A x ^ n) (h : ∀ g : inertiaGroup Γ A, g.1 • x ∈ T) (hy : y ∈ T) : ∃ g ∈ inertiaGroup Γ A, g • x =
  y := have : x ≠ 0 ∧ A x ≠ 1 := hπ.val_lt_one.rec (by cases n <;> aesop)
  by simpa using (eq_of_subset_of_ncard_le (forall_mem_range.2 h) (mod_cast hn.trans (n.le_of_dvd
    ((nonempty_orbit x).ncard_pos (isLocallyConstant_smul x).range_finite) (by
      simpa [*, ← zpow_natCast, ← zpow_mul, zero_lt_iff, ← Int.ofNat_dvd, index_stabilizer]
      using! G.exists_valuation_pow_inertia_index hπ this.1)))).ge hy

lemma IsLocalGalois.exists_inertia_smul_eq_of_pow_eq {x y n} (hn : 0 < n) (hx : x ^ n =
  algebraMap k Ω π) (hy : y ^ n = x ^ n) : ∃ g ∈ inertiaGroup Γ A, g • x =
  y := by apply exists_inertia_smul_eq_of_orbit_subset hπ ((Multiset.toFinset_card_le _).trans
  (card_nthRoots n (x ^ n))) <;> simp_all [← smul_pow', ← map_pow]

include hn hy
