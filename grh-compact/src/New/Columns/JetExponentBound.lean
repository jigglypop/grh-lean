import New.Exchange.CrudeModularData

/-! Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
New.Columns.LocalStatement).

Part of: Divisibility of the chain of theta lifts at each prime (see New.Columns.LocalStatement).

This file: Marked primes at inert p: orders of -p, parity, balance; scaled Hecke operator. Sum of
jet exponents along the chain is at least gain minus error. -/

open Nat Finset Parameters Real

variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}

instance Data.instUbCastRealRrLogLx₁ [hq : Fact p.Prime] :
  D.HasLogUpper (D.ceilLogM p) (log D.logX₁) := D.hasLogUpper_of_le
  (A := D.s) (clog_le_of_le_pow (by grw [← hq.1.two_le]; use D.nat_le_of_hasLogBound))

/-- For odd e and a top τ (`Data.tops`), the place (−p^e)τ is a top if and only if `Data.o₀` p
divides e. -/
lemma Data.placeOfInt_mul_mem_tops_iff (o : Odd e) : ∀ τ ∈ D'.tops,
  D'.placeOfInt (-p ^ e) * τ ∈ D'.tops ↔ D'.o₀ p ∣ e := by
  simp_all [o₀, tops, ← o.neg_pow, ← placeOfInt_pow, orderOf_dvd_iff_pow_eq_one]

variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

attribute [local grind] Data.IsMarked Data.IsServed
   Nat.Prime.dvd_mul
  Nat.prime_dvd_prime_iff_eq not_dvd_N₁_mul_d_of_inert star_star

/-- The number (1/(p−1) − ρ_p)L − ((1 − (p/d))/2)·C − fn³(⌊log_p L⌋ + 1), L the boxes in columns
of height below n, C a sum of coupling counts `couplingCount`; compare `norm_schurJet_le`. -/
noncomputable def Data.jetExponent p j ev := let n := D.n (j + 1); let N := boxes D.κ n
    (1 / (p - 1) - nonsplitWeight P.d p) * N + (chiK P.d p - 1) / 2 * ∑ e ≤ p.log N with Odd e ∨ p =
      P.d,
      ∑ σ, couplingCount p D.κ n ev σ (D.placeOfInt (-p ^ e) * σ) e - D.f * n ^ 3 * (p.log N + 1)

/-- If (τ, e) is a collision at p outside ev, then p ≠ d, e is odd and o₀ divides e. -/
lemma Data.IsCollision.ne_and_odd_and_dvd {p ev τ} (h : D.IsCollision p ev τ e) : p ≠ P.d ∧ Odd e ∧
  D.o₀ p ∣ e := by grind [IsCollision, tops, ne_d_of_placeClass_eq, placeOfInt_mul_mem_tops_iff]

variable {p : ℕ} [q : Fact p.Prime] {j : ℕ}

/-- For p prime, if every collision (τ, e) outside ev has e ≥ o, then `Data.collisionSum` p ev is at
most 2fa/p^o. -/
lemma Data.collisionSum_le {S o} (h : ∀ {τ e}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by
  grw [collisionSum, ((add_right_injective o).tsum_eq fun e a ↦ le.dest (by
    grind [Function.mem_support])).ge, le_norm_self (tsum _), tsum_of_norm_bounded
    (hasSum_geometric_two' (D.a / p ^ o * 2))]; simp [field]
  intro; split <;> simp [pow_add, ← div_div] <;> bound [cast_le (α := ℝ).2 q.1.two_le]

/-- For j < m and every infinite place σ, with w = `Data.nominalWeight` σ: kw ≤ `Data.lowBoxes` j σ
≤ kw + x^60, and `Data.lowColumns` j σ ≤ w + x^60. -/
lemma Data.lowColumns_lowBoxes_bounds (hj : j < D.m) σ : D.k * D.nominalWeight σ ≤ D.lowBoxes j σ ∧
  D.lowColumns j σ ≤ D.nominalWeight σ + D.x ^ 60 ∧
  D.lowBoxes j σ ≤ D.k * D.nominalWeight σ + D.x ^ 60 := by
  obtain ⟨k : D.k ∈ range (D.n (j + 1)), _⟩ := by simp [n], D.hasLogUpper_of_le (D.n_mono hj)
  use by grw [lowBoxes, ← single_le_sum (by simp) k,
    nominalWeight_le_w_sub _ 1]; rify; gcongr; norm_cast; grind [κ]
  grw [lowColumns, lowBoxes, κ_le, κ_le]; simp [k, mul_add, ← sum_mul, sum_range_id]
  grw [D.w_le_nominalWeight_add D.nat_le_of_hasLogBound, Nat.div_le_self, sub_le]; simpa [add_assoc,
    mul_add] using ⟨D.le_of_hasLogBound, D.le_of_hasLogBound⟩

/-- For a non-split prime p < x₁, j < m and any finite set ev of infinite places,
`Data.jetExponent` p j ev is at least gain(p)/m − coll + ½(1 − χ_K(p))·#(tops in ev)·a/x₁ −
f(log b)²a/(pm), with coll = `Data.collisionSum` p ev. -/
lemma Data.le_jetExponent (hj : j < D.m) (H : D.IsSmallNonsplit p) ev :
  D.gain p / D.m - D.collisionSum p ev + (1 - chiK P.d p) / 2 * #(D.tops ∩ ev) * (D.a / D.x₁) -
  D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.jetExponent p j ev := by
  obtain ⟨o, _, hs⟩ := q.1.two_le, D.hasLogUpper_of_le (D.n_mono hj), lowColumns_lowBoxes_bounds hj
  rw [gain, mul_div_cancel_left₀ _ (mod_cast by lia), jetExponent, mul_div_assoc]; set N :=
    boxes D.κ _
  generalize v : (D.a / p / _ : ℝ) = u; have z : N = #D.tops * D.a + ∑ σ, (D.lowBoxes j σ : ℝ) := by
    simp [N, lowBoxes, sum_ite, filter_ne', (by grind [n] : 1 < D.n (j + 1))]; simp [κ]
  have ⟨h3, _⟩ : D.x ^ 60 ≤ u ∧ 0 ≤ u := by grw [← v, H.1]; use D.le_of_hasLogBound; bound
  grw [h3.trans' (D.le_of_hasLogBound (F := D.n _ ^ 3)), ← show 5 * p.log N + 5 ≤ D.logB ^ 2 by
    grw [N.le_succ, natLog_le_logb, logb, ← o, ← one_sub_inv_le_log_of_pos, cast_succ, z, (hs
    _).2.2.trans (D.le_of_hasLogBound (G := D.gProd)),
      card_le_univ] <;> norm_num; use D.le_of_hasLogBound]
  have := Fintype.sum_mono fun σ ↦ hasSum_le (fun e ↦ ?_) ((((hasSum_sum (s := Iic (p.log N)) fun e
    _ ↦ hasSum_ite_eq e (ite (Odd e ∨ p =
    P.d) (couplingCount p D.κ (D.n (j + 1)) ev σ (D.placeOfInt (-p ^ e) * σ)
    e) 0 - 4 * u)).add ((D.summable_localAsk H.2 D.a σ).hasSum.mul_left (ite (σ ∈ D.tops) 1 0))).add
    ((D.summable_localAsk H.2 (D.nominalWeight σ) σ).hasSum.mul_left ↑D.k)).add (hasSum_ite_eq 1
    (ite (σ ∈ D.tops ∩ ev) (D.a / D.x₁) 0))) ((hasSum_live_inv_pow H.2 (D.κ σ 1 + D.lowBoxes j
    σ)).add ((hasSum_live_inv_pow H.2 D.a).summable.indicator {e | D.IsCollision p ev σ e}).hasSum)
  have : 0 ≤ 4 * D.f * u * (p.log N + 1) + D.collisionSum p ev := by rw [collisionSum]; positivity
  obtain ⟨_, h⟩ | ⟨_, h | h⟩ := chiK_cases P.d p <;> simp +contextual [sum_filter, ← mul_sum,
    IsCollision, collisionSum, h, forcedPart, κ, z, @sum_comm ℕ, localAsk, ← sum_mul, -mem_inter,
    Set.indicator, IsSmallNonsplit] at * <;> linarith
  simp [couplingCount, ↓← lowColumns.eq_1, ↓← lowBoxes.eq_1, add_div, ite_div, ite_and,
    posPart_eq_ite, κ, IsCollision, Set.indicator]; wlog h : Odd e ∨ p = P.d; grind; set σ' :=
    _ * σ; cases' e with e
  simp at h; have h6 τ := (hs τ).2.1.trans (D.le_of_hasLogBound.trans (h ▸ v.le))
  have (τ) (_ : τ ∉ D.thick) :=
    (hs τ).2.2.trans (.trans (by simpa [nominalWeight, *] using D.le_of_hasLogBound) v.le)
  grind +splitImp [tops, placeClass_of_thick, @ne_d_of_placeClass_eq _ D p 0 σ]
  have : e = 0 → D.a / D.x₁ ≤ D.a / p ^ e.succ := by bound
  have d := monotone_div_right_of_nonneg (α := ℝ) (p ^ e.succ).cast_nonneg
  grind [d D.a.cast_nonneg, min_le_left, min_le_right, nominalWeight_nonneg, d (hs σ).1,
    D.nominalWeight_mem_Icc σ', d (D.lowBoxes j σ).cast_nonneg,
    (by bound : 0 ≤ D.k * D.nominalWeight σ'), show D.lowColumns _ σ /
    p ^ e.succ ≤ u by grw [← v, (hs σ).2.1, div_right_comm]; gcongr; use D.le_of_hasLogBound; bound]

