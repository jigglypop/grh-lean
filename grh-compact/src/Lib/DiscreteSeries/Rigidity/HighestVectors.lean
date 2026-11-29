import Lib.General.LinearAlgebra.CommonEigenvectors
import Lib.DiscreteSeries.Rigidity.CasimirBound

/-! Supporting lemmas (textbook or folklore).

Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic vectors
(known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

This file: Highest weight vectors exist; filtration steps are spanned by lowering words,
finite-dimensional. -/


open Finset Pi Submodule Module GlModule LinearMap End
variable {n} [Fintype n] {H} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε} {l :
  HCParam ε} {ρ : GlModule n H} {ν x s g} (hx : l.IsKHighest ρ ν x) [hg : l.HasGap g]

/-- For a list of index pairs (a, b), the vector ν + Σ (e_a − e_b): the weight of the product of
the E_ab applied to a vector of weight ν. -/
noncomputable def wordWeight (ν : n → ℤ) :=
  List.foldr (fun (a, b) ↦ (· + (single a 1 - single b 1))) ν

attribute [local simp] word wordWeight map_single_mul_single add_smul HCParam.IsKHighest
  hasEigenvalue_iff Submodule.eq_bot_iff
local add_aesop_rules 1% (by rw [apply_apply_eq_swap_add_bracket])

include hx

lemma HCParam.IsKHighest.E_word_eq_wordWeight_smul w a : ρ.E a a (ρ.word w x) =
  (wordWeight ν w a : ℂ) • ρ.word w x ∧
  |wordWeight ν w a - ν a| ≤ w.length := by
  induction w <;> constructor <;> [aesop; aesop; aesop; (simp_all; grind)]

include hg

