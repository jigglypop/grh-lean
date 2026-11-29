import New.Filling.LevelBridge

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

Part of: Agreeing characters force shared vectors up the flag (see New.Filling.BoxPartition).

This file: Chinese remainder lift at level primes; fixers of frame vectors modulo them. Levels,
normal forms, cells, near and congruent terms, boxes and size parameters. -/

noncomputable section

open Fintype Function Matrix

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰}

/-- At the chosen place w, the component s_w (its inverse adjoint if d.1 is true, that is,
modulo w̄) fixes the nonzero vector of the span of the frame with coordinates d.2. -/
def Filling.vectorFixer {i} (w : S.chosenPlaces i) (d : _ × {v : _ → ResField w.1 // v ≠ 0}) :=
  (MulAction.stabilizer _ (inclMatrix _ 𝔰.besselFrame *ᵥ d.2.1)).comap (.mk' (fun s : S.GRes ↦
  S.idOrInvAdjoint d.1 (s i w)) (by simp))

/-- For some finite set of primes w or w̄ above g with product of norms at least x, s fixes
modulo each a nonzero vector of the span of the frame. -/
def Filling.FixesNormAtLeast s x := ∃ A : Finset ((Σ i, S.chosenPlaces i) × _), x ≤ ∏ p ∈ A,
  S.levelPrime p.1.1 ∧ ∀ p ∈ A, ∃ v, s ∈ S.vectorFixer p.1.2 (p.2, v)

variable {R} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)

/-- For a square matrix T on the middle coordinates, the two-row block diagonal matrix with two
copies of the row of T indexed by z. -/
abbrev Filling.zFormPair := T.toRows₂.fromBlocks 0 0 T.toRows₂

variable [StarRing R] {T : 𝔰.Form R} (γ γ' : T.G) (c c')

/-- The frames f and γf satisfy fx = γfy for some coefficient vectors x, y that vanish at
indices above a and have x_a = c, y_a = c'. -/
def HasCommonFlagVector a := ∃ x y, frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y ∧ x a = c ∧ y a = c' ∧
  ∀ b > a, x b = 0 ∧ y b = 0

/-- For one c with c c̄ = 1 and every index a ≥ j (counted from 0), the flags of f and γf share
a vector with leading coefficients c and 1 at a. -/
def IsNormalForm (j : ℕ) (γ : T.G) := ∃ c, c * star c = 1 ∧ ∀ a, j ≤ a.1 →
  HasCommonFlagVector γ c 1 a

variable (S : Filling E 𝔰) (c : _)

/-- The Gram matrix over E of the form h on V: two dual isotropic blocks of rank ϱ around the
Gram matrix T of X₀⊕Ez. -/
abbrev Filling.ratGram := (S.ratMiddle E).splitGram

/-- For a class c, the inverse of the matrix `Filling.classBasis` c; it takes rational coordinates
to coordinates in the basis of the lattice h_cΛ₀. -/
def Filling.classCoord := (S.classBasis c)⁻¹.1

/-- The matrix whose columns are the standard basis vectors of X₀, written in the basis of the
middle part of the lattice of the class c. -/
def Filling.classCoordX₀ (c : S.Classes) := middleBaseChange 𝔰 S.piBar * c.out⁻¹.1.1

variable (j) (γ : S.G E)

/-- γ has level j ≤ ϱ+1: `IsNormalForm` j holds, the leading minor D_j of Z(γ) is nonzero, and 𝗀(γ)
≠ 0 exactly when j = ϱ+1. -/
def Filling.HasLevel := IsNormalForm j.1 γ ∧ leadingMinor (S.frameProducts γ) j ≠ 0 ∧
  (𝔰.ϱ < j ↔ S.termDisc γ ≠ 0)

/-- The product over the infinite places v of E of the absolute values |𝗀(γ)|_v, where 𝗀(γ) =
|D_{ϱ+1}|² − N²|D_ϱ|². -/
def Filling.termDiscNorm := ∏ v, ‖Φ v (S.termDisc γ)‖

/-- The set of archimedean points y such that at every infinite place y_v lies in `frameBox` of size
`Filling.boxSize` and `besselSize` y_v ≤ b^{6(ϱ+1)+2}. -/
def Filling.boxedPoints :=
  {y : NumberField.InfinitePlace E → 𝔰.G₁ | ∀ v, y v ∈ frameBox S.boxSize ∧ InCut (y v) S.b}

/-- The rational element γ is near: there is an archimedean point y such that both y and γ⁻¹y
lie in the set `Filling.boxedPoints` of boxed points. -/
def Filling.IsNear := ∃ y ∈ S.boxedPoints, (S.ratToInf γ)⁻¹ * y ∈ S.boxedPoints

