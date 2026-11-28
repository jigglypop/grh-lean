import New.Data.AdmissibleData

/-! Part of: Divisibility of the chain of theta lifts at each prime (see
New.Columns.LocalStatement).

This file: Names for asked divisibility, gain, loss, short and served primes. Coupling count and
exponent of the jet divisibility theorem; weights of the data. The sum of p^{−e} over e ≥ 1,
e odd or p = d, is
(1/(p−1) − ρ_p)/ω_p for non-split p, ω_p = (1 − (p/d))/2, ρ_p = `nonsplitWeight`. -/

noncomputable section

namespace Data

variable {P} (D : Data P) (p : ℕ) (τ h)

/-- The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
x₁ and inert or ramified in K. -/
abbrev IsSmallNonsplit := p < D.x₁ ∧ chiK P.d p ≠ 1

/-- p is short if p ≡ ±1 modulo m. -/
def IsShortPrime := D.m ∣ p - 1 ∨ D.m ∣ p + 1

/-- The least natural number 𝔯 with m ≤ p^𝔯 (for p > 1). -/
def ceilLogM := p.clog D.m

/-- The order o₀ of the class modulo N₀ of the infinite place named by −p; for p prime to N₁,
the order of −p in (ℤ/N₀)^×. -/
def o₀ := orderOf (P.placeClass ⟨_, rfl⟩ (D.placeOfInt (-p)))

/-- p is served if (p|d) = −1, p is not short, and the order o₀ of −p modulo N₀ is odd and at most
𝔯 = `Data.ceilLogM` p; so −p^e ≡ 1 modulo N₀ for some odd e ≤ 𝔯. -/
def IsServed := chiK P.d p = -1 ∧ ¬D.IsShortPrime p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogM p

/-- The number of columns of height h at τ: a for h = 1 at tops, w_1(τ) − ⌊(k+t+1)/2⌋ for h = k,
𝗁 − (t+1) for h > k, h ≡ k mod t+1, else 0. -/
def κ := ite (h = 1) (ite (τ ∈ D.tops) D.a 0) (ite (h = D.k) (D.w 1 τ - (D.k + D.t + 1) / 2)
    (ite (D.k < h ∧ D.t + 1 ∣ h - D.k) (D.h - (D.t + 1)) 0))

/-- The determinant exponent of the weight at stage j and place τ: 0 for j = 0, else ⌊𝗇_{j−1}/2⌋
− w_j(τ). -/
def lastEntry j τ := ite (j = 0) 0 (D.n (j - 1) / 2 - D.w j τ : ℤ)

/-- The number h₂ − ⌊(t+1)/2⌋ if h ≥ k and h ≡ k mod t+1, else 0: the columns of height h that
keep their height under branching to Y_m. -/
def keptColumns := ite (D.k ≤ h ∧ D.t + 1 ∣ h - D.k) D.reducedHalfGap 0

/-- Columns of height h at τ of the weight on Y_m: c(h) + (κ_τ(h+1) − c(h+1)), c = `keptColumns`. -/
def columnsY := D.keptColumns h + (D.κ τ (h + 1) - D.keptColumns (h + 1))
