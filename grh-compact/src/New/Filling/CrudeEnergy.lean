import New.Filling.BlockBound

/-! Incoherent and degenerate pairs are negligible. The second moment of the Poincaré series expands
over pairs of rational elements congruent mod g, and discriminant gains, lattice counts and a
weighted Schur test isolate the main term by showing that degenerate terms and pairs with different
Levi parts are negligible and that the rest shrink where frames meet mod g. Discarding small cells
and off-diagonal terms of Petersson-type and relative trace formulas by congruences and counts is
known. Related work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023;
Kowalski–Saha–Tsimerman, Local spectral equidistribution for Siegel modular forms, 2012; Blomer,
Density theorems for GL(n), 2023.

Part of: Agreeing characters force shared vectors up the flag (see New.Filling.BoxPartition).

This file: Agreeing characters with vanishing discriminant force a level; disagreeing terms
contribute zero. Energy of a stable set: incoherent and degenerate pairs of terms are negligible. -/

open Fin Classical ENNReal Matrix MeasureTheory MulAction Set

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}

attribute [-instance] IdemSemiring.toCanonicallyOrderedAdd IdemSemiring.toMulLeftMono
  IdemSemiring.toMulRightMono

attribute [local instance high] Side.cut

attribute [local irreducible] Filling.mainEnergy Filling.termPosition

variable [StablyUnram E]

variable [ok : S.IsAdmissible] {C w : ℝ} (hC : 0 ≤ C) {Ω : Set _} {T X} (hT : S.IsStable T)
  (h₁ : (∃ γ ∈ T, ∃ c c', ∃ s ∈ Ω, γ ∈ S.termsOver c s c' ∧ IsNormalForm 0 γ) →
  S.tailScale ^ 20 * S.besselEnergy ≤ C)
  (hx : X ≠ 0) (hq : ∀ s ∈ Ω, S.FixesNormAtLeast s X) (hw : 0 ≤ w) (hz : S.besselEnergy ≤ C)

include hC hT h₁ hx hq hw hz
