import New.Exchange.RowsReached
import New.Exchange.GridFirstColumns
import New.Endgame.ShortAndEnough
import New.Rows.RowVolume
import New.Selmer.TwistForRows
import New.Selmer.DenominatorBound
import New.Trace.GoodFormTransfer
import New.Rows.Separation
import New.Selmer.ValueFamilies
import Lib.GaloisRep.BaseChange.BaseChangeLabel
import Lib.Adelic.CuspForms.BaseLevel
import New.Selmer.AptTupleDefs
import Lib.GaloisRep.Main.AvatarCompatibility
import Lib.GaloisRep.LocalGlobal.LocalTranslates
import Lib.Weil.CompactLift.RallisFormula
import Lib.GaloisRep.BaseChange.ParahoricColumns
import New.Rows.ComparisonForms
import New.Rows.MonomialCoefficientVector
import Lib.SiegelWeil.SingularForms.SingularForms
import Lib.Weil.DualPair.FourierCoefficient

/-! Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).

This file: Theorem C (`Data.integral_forms_long`: a lower bound for the covolume of the lifts of an
almost spanning family of small index), and the family given by Theorems A and B. -/

open Finset LinearMap Real Submodule LevelPlaces.LevelForm

variable {P} {D : Data P} {n} {y : Fin n → _} {δ V} (i : LinearIndependent ℂ y) (hn :
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)

include i hn I hV

/-- Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at
most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main
− 3fa log⁴ b) ≤ V + 2δ. -/
axiom Data.integral_forms_long
    {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → SubmoduleElem D.rows} {δ : ℝ} {V : ℝ} (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * (↑D.rowDim : ℝ) ≤ (↑n : ℝ)) (I : D.IndexLe y δ) (hV : ∀ (σ : ℂ ≃+* ℂ), LevelPlaces.LevelForm.covolumeSq ((⇑(D.Θ 1) : ↥D.rows → (D.levelPlaces (Data.MFoldTwist.toTwist 1).toTameChar).LevelForm (Data.lastResLevel (Data.MFoldTwist.toTwist 1).toTameChar) (Data.lastLevelChar (Data.MFoldTwist.toTwist 1).toTameChar) D.columnsY (D.lastEntry D.m)) ∘ y) σ ≤ Real.exp V) : D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
  V + 2 * δ

omit I hV i hn

/-- There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²)
fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa
log⁴ b)) at all σ ∈ Aut ℂ. -/
axiom Data.exists_family_covolumeSq_le (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget))
