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

variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

lemma Data.p_mem_inducedPlace σ : ↑p ∈ (D'.inducedPlace σ).1 := natCast_mem_placeOfEmb _

lemma Data.inducedPlace_mul σ τ : D'.inducedPlace (σ * τ) =
  τ • inducedPlace σ := by ext; simp [inducedPlace, phi_mul]

attribute [local grind] Data.IsMarked Data.IsServed Data.p_mem_inducedPlace
  Data.inducedPlace_mul Nat.Prime.dvd_mul
  Nat.prime_dvd_prime_iff_eq not_dvd_N₁_mul_d_of_inert smul_eq_star_iff_inert star_star

variable {p : ℕ} [q : Fact p.Prime] {j : ℕ}
