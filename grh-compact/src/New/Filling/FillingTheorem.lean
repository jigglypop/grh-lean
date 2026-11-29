import New.Filling.Moments
import New.Columns.TwistedHeckeType
import New.Trace.LabelRigidity
import New.Filling.FillingAdmissible
import New.Seesaw.EqualLinesOrbit
import New.Filling.LatticeChart
import New.Seesaw.EdgePair
import Lib.Weil.Periods.UnfoldingStep
import New.Trace.GoodFormTransfer
import New.Rows.Separation

/-! Translates of the columns fill the rows. For every subspace F of the rows, some level translate of the projected Poincaré series keeps, modulo F, ramified columns of dimension at least nearly ½(1 − dim F/dim rows) times that of all columns, so rows exist and few translates span almost all rows, which gives the basis for the Gram determinant. Spanning by Poincaré series and the link between least second moment and tight frames are known. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Compactly supported Poincaré series and existence of cusp forms, 2010. -/

open Filling Module Submodule

variable {P} (D : Data P) (c : ℂˣ)

/-- The Poincaré series 𝒫 as a linear map from columns on X₀ to forms of parameter ς and level g
on Y₀, chosen to realise `Filling.Fits.poincare`. -/
noncomputable def Data.poincare : D.Column →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.filling_fits.poincareMap.1 ∘ₗ D.columnCoords

/-- Filling theorem: for c ≠ 0 and each space F of rows, with φ = dim F / dim(rows), some s in the
finite level group 𝖦 = `Data.G` (e₀ = `Data.e₀` projects to rows) has dim
(|𝖦|e₀s𝒫cE)⁻¹F ≤ ((1 + φ)/2 + b⁻²) dim Col. Here 𝒫 is the Poincaré series and E = `Data.ramifyingOp`
univ maps columns onto ramified columns.

Translates of the columns fill the rows. -/
axiom Data.ramifiedColumns_fill_rows :
  IsSpread (D.goodProjTranslate · ∘ₗ D.poincare ∘ₗ (c.1 • D.ramifyingOp .univ)) (D.b ^ 2)⁻¹

/-- For admissible data D, the space of rows has nonzero finite dimension over ℂ.

Translates of the columns fill the rows. -/
lemma Data.finrank_rows_ne_zero : finrank ℂ D.rows ≠ 0 := fun e ↦ (D.ramifiedColumns_fill_rows 1
  ⊤).rec fun _ ↦ by erw [finrank_top, e]; norm_num [finrank_pos_iff.2 D.columnCoords.nontrivial,
  ← lt_tsub_iff_left]; use D.lt_of_hasLogBound
