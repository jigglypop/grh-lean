import Lib.General.NumberTheory.ZeroSymmetry

/-! Known result: Voronoi's congruence for twisted power sums and trivial zeros of Dirichlet
L-functions. The form here is twisted by a possibly imprimitive character and stated for power sums.
One non-zero integer with an explicit size bound is divisible by the Stickelberger elements for all
primes, characters ψ with ψ(−1) = −(−1)^e, and coefficient rings. Source: K. Ireland, M. Rosen, A
Classical Introduction to Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M.
Eberl, Kummer's congruence, Archive of Formal Proofs 2024.

This file: Twisted Voronoi congruence, trivial zeros, one bounded integer divisible by all
Stickelberger elements. -/

open Finset DirichletCharacter Matrix Nat Polynomial Complex NeZero ZMod Real

lemma Nat.ModEq.coprime_of_modEq_one {a b} (h : a ≡ 1 [MOD b]) : a.Coprime b := by simpa using
  h.gcd_eq


variable (N e : ℕ) [NeZero N]

/-- Each prime l has some c ≡ 1 mod N, l ∤ c, with (c^e − 1)(c^{e+1} − 1) ∣ X; and for every c ≡
1 mod N and character ψ mod N into a characteristic zero domain O with (−1)^eψ(−1) = −1, one
w in O has (c^{e+1} − 1)X ≡ 2w∑_{0≤a<Nm} ⌊ca/(Nm)⌋a^eψ(a) mod m for all m ≥ 1 prime to c. -/
def IsStickelbergerBound X := (∀ l, Nat.Prime l → ∃ c, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) *
  (c ^ (e + 1) - 1) ∣ X) ∧ ∀ c, c ≡ 1 [MOD N] → ∀ O [CommRing.{0} O] [IsDomain O] [CharZero O] (ψ :
  DirichletCharacter O N), ψ (-1) = -(-1) ^ e → ∃ w, ∀ m [NeZero m], m.Coprime c → ↑m ∣
  (c ^ (e + 1) - 1) * X - 2 * w * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * ψ a)

attribute [local grind =] neg_one_pow_eq_ite Even.eval_neg Odd.eval_neg

