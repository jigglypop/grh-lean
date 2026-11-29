import Lib.ClassField.Places.SelmerDefs

/-! Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

This file: Cocycles obeying relations among u(g)-1, extension by Artin-Rees; blocks of a lift. -/

noncomputable section


open Matrix LinearMap Module Submodule Finsupp Ideal
variable {O X G σ d} [CommRing O] [Group G] [Fintype σ] [Fintype d] (u : X → G →* Matrix σ σ O)
  (ρ : G →* Matrix d d O) [Finite X] [IsNoetherianRing O]

/-- The cocycles c: G → (O/a)^d for ρ, continuous or not, with Σθ(g)c(g) = 0 for every finitely
supported θ: G → O such that Σθ(g)(u_x(g) − 1) = 0 for all x. -/
def obeyingCocycles (a : O) := obeying (cocycleRels ρ) (QuotSpan a) ⊓
  ⨅ θ ∈ (linearCombination O fun g ↦ (u · g - 1)).ker, ((bilinearCombination O O).flip θ).ker

/-- The index sets of the blocks of a row plus string: r for the row, one point for each of the
t characters. -/
def RowBlockIndex (r : Type) {t} : Option (Fin t) → Type | none => r | _ => Unit

variable {t ℓ} [ThePrime ℓ] {E} [Field E] [EmbeddedNumberField E] {O :
  CoeffRing ℓ} (T : Gal(Ω/E) →* Matrix d d O) (i)

instance : Fintype (@RowBlockIndex d t i) := i.rec ‹_› fun _ ↦ PUnit.fintype

