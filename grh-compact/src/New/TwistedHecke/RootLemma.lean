import New.TwistedHecke.ClassMeans

/-! A term least in all frames obeys Frobenius inequalities. When a Levi group acts on polynomials
in a circle of variable sets by Frobenius twists and inverse transposes in turn, a term least for
valuation plus a suitable weight among all translates has exponents obeying linear inequalities
(Stepanov's count of zeros against degree), which are used to bound the Hecke operator's divisors.
Twisted Dickson forms on Frobenius twists of symmetric powers, weight inequalities via the Lang map
and counts of zeros against degree are known. Related work: Ghate–Jana, Modular representations of
GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of G-zips,
2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.

General lemmas of commutative and general algebra (textbook or folklore).

This file: Root lemma: a term least in all frames obeys Frobenius inequalities; Gauss
filtrations. -/

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal


variable {σ R A N k W} [CommRing R] [CommRing A] [Algebra R A] (F : ℝ → AddSubgroup R) (c : σ → ℝ)
  (w : R) (t : ℝ) (χ : MvPolynomial σ R →ₐ[R] A) [NeZero N] [CommRing W] [IsLocalRing W]
  (T : TwistingData N W R)

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration extends SetLike.GradedMonoid F where antitone : Antitone F

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

/-- For a ring element w and real t, the additive subgroup of elements divisible by w to the
power max(⌈t⌉,0). -/
@[simp] def adicFiltration := mk ⟨⟨{x | w ^ ⌈t⌉₊ ∣ x}, .add⟩, by simp⟩ .neg_right

instance : IsRealFiltration (adicFiltration w) where
  one_mem := by simp
  mul_mem _ _ _ _ a b := by simp_all; grw [ceil_add_le, pow_add, a, b]
  antitone _ _ _ _ := .trans (by gcongr)

/-- The Gauss filtration: for subgroups F_t of R and variable weights c, the additive group of
polynomials whose coefficient at each x^α lies in F_{t − c·α}. -/
def gaussFiltration := mk ⟨⟨{f : MvPolynomial σ R | ∀ α, f.coeff α ∈ F (t - weight c α)},
  by aesop⟩, by simp⟩ (by simp)

variable {c t F w} {a a' : Fin k}

lemma monomial_mem_gaussFiltration {α x} : x ∈ F (t - weight c α) →
  monomial α x ∈ gaussFiltration F c t := fun _ _ ↦ by aesop

instance [IsRealFiltration F] : IsRealFiltration (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simp [one_mem_graded])
  mul_mem _ _ f _ h h' _ := f.coeff_mul .. ▸ sum_mem fun (a, b) ↦ by
    simp; grind [mul_mem_graded (h a) (h' b)]
  antitone _ _ _ _ := (antitone (by grind) <| · ·)

