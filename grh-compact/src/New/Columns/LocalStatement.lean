import New.Columns.SizeEstimates
import New.Columns.TwistedHeckeType

/-! Scaled Hecke operators repair divisibility at inert primes pairing tops. Each lift may lose
divisibility at an inert prime p pairing two tops, but outside a sparse set of p the chain regains
the predicted power of p, up to about one lift's loss, on the image of scaled Hecke operators above
p applied once per lift, and this image has small index once enlarged by a p-power multiple of all
columns. Hecke operators passing through theta lifts, p-power scaling by weight and p-adapted lifts
at ordinary p are known. Related work: Rallis, Langlands' functoriality and the Weil representation,
1982; V. Lafforgue, Estimées pour les valuations p-adiques des valeurs propres des opérateurs de
Hecke, 2011; Z. Liu, Test Schwartz functions at p for theta lifts of Hida families, arXiv
2510.21644, 2025.

Divisibility of the chain of theta lifts at each prime. For each prime p and twist of conductor
prime to p, the chain is divisible by the predicted power of p, less an error, on a submodule of the
ramified columns whose index has mean exponent at most that error, and the errors times log p have a
small sum, which gives the divisibility side of the product formula. The p-integrality of single
theta lifts is known. Related work: X. Zhang, Non-vanishing mod p of theta lifts for
(O(2n+1),Mp(4n)), 2022; Berger, Arithmetic properties of similitude theta lifts, 2009; Prasanna,
Integrality of a ratio of Petersson norms, 2006.

Short columns span, and the size of all conjugates of the chain. Columns ramified at the level prime
N have nearly full dimension and are spanned by forms integral at all primes with all conjugates
small, and the untwisted chain of lifts enlarges squared norms of all conjugates by at most an
explicit factor, which gives the size side of the product formula. Algebraic modular forms as values
on lattice classes and short lattice bases are known. Related work: Gross, Algebraic modular forms,
1999; Greenberg–Voight, Lattice methods for algebraic modular forms on classical groups, 2014;
Minkowski, Mahler, short lattice bases (geometry of numbers).

This file: Scaled Hecke operator passes the chain; divisibility on its image at non-split primes.
Explicit bound for all conjugates of the untwisted chain of lifts. Chain of lifts is divisible by
predicted p-power on a submodule of small index. -/

open Polynomial Finset Gf Kernel Module Parameters Real Submodule

variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ} {ϑ : D.Twist} {Ψ}
  (H : Data.IsGoodDatum ϑ Ψ) (hQ : p.Coprime ϑ.levelNorm) {v} (hv : v ∈ Data.integralColumns) (hΛ :
  D.IsMarked Λ)

include H hQ

omit H hQ

/-- Size bound. Let Ψ be good for the trivial twist, σ in Aut ℂ. If a column φ has ‖σφ‖² ≤ e^B
everywhere, then ‖σB_μφ‖² ≤ exp(B + h₀ + 2∑_p gain(p) log p + fa(log b)³) everywhere, p < x₁
non-split, h₀ = `Data.heightPerRow`. -/
lemma Data.weylNormSq_Bmu_le (H : IsGoodDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ B} (hB : ∀ g,
  weylNormSq (σ ∘ φ.1.1 g) ≤ exp B) h : weylNormSq (σ ∘ (D.Bμ .one Ψ φ).1 h) ≤
  exp (B + D.heightPerRow + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * log p + D.budget) :=
  (D.weylNormSq_restrictToY_le σ ..).trans ((exists_chain_eq_sum H.joint_invariant (fun _ _
  y ↦ √(weylNormSq (σ ∘ y))) (by bound) (fun _ _ _ _ _ _ ↦ (P.norm_jet_le_of_isAdmissibleComb
  (.single _ ⟨⟩) ..).2 D.a.succPNat (isLiftWeight_kappa ..)) (by bound) _).elim fun f e ↦ by
  erw [← sq_sqrt (weylNormSq_nonneg (σ ∘ _)), ← e.2]
  grw [← le_branchExp, sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]; simp
  grw [e.1 _ _ ‹_›, ← sum_mul, Fin.sum_const, nsmul_eq_mul, (id (H.size_le rfl σ) : Ψ.1.sum _ ≤ _),
    Nat.cast_prod, prod_range, prod_range,
    D.card_stdClasses_le_exp (principalLevel_le_columnLevel ..) (by simp [↓card_X, n])]
  simp [-sum_add_distrib, ← exp_sum, ← exp_half, ← exp_add,
    ← exp_nsmul, ↓card_X, ↓norm_map_star_piG_sq,
    ← inv_div (P.bigOmega _), -inv_div, ← sub_eq_add_neg, ← add_sub, ← jetSize.eq_1, n]
  grw [nonsplitPrimes, ← filter_filter, sum_filter_of_ne fun _ _ ↦
    mt fun h ↦ by simp [gain, forcedPart, localAsk, h],
    ← tsub_le_iff_left, sum_le_sum fun (j : Fin D.m) _ ↦ have := D.hasLogUpper_of_le j.2.le; by
    grewrite [jetSize_le_add _ (D.diagramWeight_le_by_index j.2 ..),
      D.diagramWeight_le_by_index j.2, show ite .. + _ ≤ 2 * D.a by grind [κ,
      (D.nat_le_of_hasLogBound : D.b₁ + D.b₂ + D.h₂ + D.h₂ ^ 2 ≤ D.a)], (?_ : _ - _ ≤ ↑D.m)]
    simp [← mul_sum, ↓apply_ite D.jetSize, jetSize, sum_ite, filter_ne', ← Nat.Ico_zero_eq_range]
    grw [(?_ : _ * _ + _ ≤ D.b), (?_ : D.k + _ ≤ √D.b)]
    repeat use D.le_of_hasLogBound]
  simp [heightPerRow, dirCost, jetSize, (D.le_of_hasLogBound : D.nominalWeight _ ≤ D.a), gain,
    forcedPart, κ, apply_ite, ← mul_sum, sum_mul, add_mul, mul_assoc, (filter ..).sum_comm,
    D.primeSum_eq_sum_localAsk .refl, -tsub_le_iff_right]; ring; use D.le_of_hasLogBound)

seal Space.weightRep Space.embFin

include H hQ hv

omit H hQ hv

