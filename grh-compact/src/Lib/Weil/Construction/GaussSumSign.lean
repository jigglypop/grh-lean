import Lib.Adelic.Unitary.SpaceGram
import Gear.ThetaCalculus

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Sign of a Gauss sum fixed modulo 4 by orbits of order four. -/

/-- Let X be a finite abelian group without 2-torsion, f(f(x)) = −x, F an f-invariant function
with values roots of unity, F(0) = 1, ∑F real, r ≡ 1 mod 4 an integer. If |c| = 1 and c·r^a
= (∑F)·r^b, then c = 1. -/
lemma eq_one_of_orbits {X} [AddCommGroup X] [Fintype X] (f : X → X) (F : X → ℂ) r {a b c}
    (hr : r ≡ 1 [ZMOD 4]) (h₀ : F 0 = 1) (h : ∀ x, IsOfFinOrder (F x) ∧ F (f x) = F x ∧ f (f x) = -x
    ∧ (-x = x ↔ x = 0)) (hc : ‖c‖ = 1) (re : IsSelfAdjoint (Finset.univ.sum F))
    (e : c * r ^ a = Finset.univ.sum F * r ^ b) : c = 1 :=
  Gear.ThetaCalculus.gear_orbit4_sign_eq_one f F r hr h₀ h hc re e
