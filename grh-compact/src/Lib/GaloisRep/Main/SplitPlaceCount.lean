import Lib.Shimura.HeckeTower.WildType
import Lib.GaloisRep.Main.AttachedDefs

/-! Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Enough places above a split quadratic place, using roots of unity. -/


open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset
variable {E} [Field E] [NumberField E] [IsCMField E] {d} [HasQuadSubfield d E] {w : FinPlace E}

lemma IsSplitPrimeToDisc.star_ne (h : IsSplitPrimeToDisc (w.below (QuadField d))) :
  w.IsSplit := by grind [below_star, star_ne_and_prime_norm]

lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) : ∀ᶠ w in cofinite,
  w ∉ S ∧ star w ∉ S ∧
  ↑ℓ ∉ w.1 := by simpa [↓eventually_and, finite_natCast_mem] using! S.finite_toSet.star

