import New.Seesaw.AdmissibleComb
import New.Seesaw.EdgePair
import New.Seesaw.NamesAtSplitLevel

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Denominator control under adjoints and conjugation; membership in the glued lattice.
Evaluated vacua are admissible translates of the neighbour-lattice vacuum, the sum τ_N. -/

open AddSubgroup Finset Grading Kronecker stdLattice Matrix RingHom Space Valued Weil WeilData

variable {E n n₀ : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n] {q : ℕ}

section

attribute [local simp] mem_intGL weightedTranslations

/-- For an integral finite adele β, the function on ι ⊕ κ equal to β on ι and to its conjugate
β̄ on κ. -/
noncomputable def selfOrConj {ι κ} (β : Ô E) (j : ι ⊕ κ) := ite j.isLeft β.1 (star β)

end


variable {E ι ι' ι'' X X' X'' μ q : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι']
  [Fintype ι''] [Fintype X] [Fintype X'] [Fintype X''] [Fintype μ] [Fintype q] {ε : ι → ℤˣ}
  {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  [WeilData E] {N : ℕ} [Fact N.Prime] {m : ℕ} {m' : ℕ} {m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
  {Y' : Grading V' N (X' ⊕ _) m'} {Y'' : Grading V'' N μ m''} {a : (𝔸f E)ˣ} {π : (𝔸f E)ˣ}
  {u : ↥(unitary (𝔸f E))} (κ : (X ⊕ Unit) ⊕ X'' ⊕ Unit → _) (hL' : Y'.SpansLattice a π u)
  {P : Finset (FinPlace E)} {β : Ô E} (δ : 𝔸f E) (hN : ∀ w, ↑N ∈ w.1 → δ w = 1 ∧ v (β.1 w) = 1)
  (hP : IsSplitLevel P N) (hq : IsSplitSquarefree P ↑N π) (h1 : δ * star δ = 1)
  (hG : ∀ b, star β.1 * κ b ∈ Ô E ∧ selfOrConj β b * κ b ∈ Ô E) (hκ : ∀ b, κ b = 1 ∨ κ b = δ)
  (hδ : (star α * α⁻¹).1 * divStar a = δ)

