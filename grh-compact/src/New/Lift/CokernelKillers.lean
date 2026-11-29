import New.Lift.CupProductBound
import New.Lift.HodgeExpansion

/-! Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

This file: Low and far weight windows, gap condition, sum of valuations over two intervals.
Annihilators p^κ E^s of cokernels of Kisin modules on crystalline extensions. S ⊂ A_inf is the
power series ring of the Kummer chart, z its variable, E = z^e·(unit) + p; a letter is a unit of
the field with p^f elements (`Lift.KummerChart.Letter`). -/

open Finset Int Ideal Submodule Lift.KummerChart.JumpLattice

namespace Lift

/-- The condition that the finite set U of integers lies in [−η, η] ∪ ε·[b, b + W], the union of
a low and a far window, for a sign ε. -/
abbrev IsInJumpWindow (η : ℕ) (ε : ℤˣ) (b W : ℕ) (U : Finset ℤ) := ∀ u ∈ U, -η ≤ u ∧ u ≤ η ∨
  ε.1 = 1 ∧ b ≤ u ∧ u ≤ b + W ∨ ε.1 = -1 ∧ b ≤ -u ∧ -u ≤ b + W

attribute [scoped grind =] Units.val_neg

/-- For an integer t, the system of exponents (a, u) ↦ t − u for a = 0 and −u for a > 0. -/
@[grind] def raisedAtE (t : ℤ) a u := ite (a = 0) t 0 - u

/-- The finite set of integers [−n, n] ∪ [i − n, i + n], two windows of radius n centred at 0
and at i. -/
noncomputable abbrev twoWindows (n : ℕ) (i : ℤ) := Icc (-↑n) ↑n ∪ Icc (i - n) (i + n)

/-- The prime-to-p gap condition: p divides no nonzero integer within distance n of 0, b or −b. -/
def NoMultipleNear (p n : ℕ) b := ∀ y ∈ twoWindows n b ∪ twoWindows n (-b), ↑p ∣ y → y = 0

end Lift

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {S :
  Lift.KummerChart.PairingSide O} {r l : ℕ} {i : Lift.KummerChart.Letter} {a c n κ : ℕ} {f :
  k.S} {s : Ainf} {L : Lift.KummerChart.JumpLattice O}

namespace Lift.KummerChart.PairingSide

variable (S i) in
/-- For c in C and a letter i, the image of 1⊗c in W(C^♭)⊗C under the projector to the letter i. -/
noncomputable def constantAt : S.C →ₗ[ℤ_[p]] S.trivLattice.Ambient :=
  (S.trivLattice.letterProj i).restrictScalars _ ∘ₗ DiagTensor.mk (ρ := .of _) 1


