import Lib.Weil.Unramified.HeckeTransfer
import Lib.SiegelWeil.Formula.ZeroTermHeight

/-! Part of: Siegel–Weil formula in the convergent range (known result; see
Lib.SiegelWeil.Formula.SiegelWeilFormula).

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: Invariant functional small against the positive Eisenstein series vanishes, by one Hecke
operator. Normal form, Siegel sets and uniform convergence of the Siegel Eisenstein series. -/

open Finset Matrix Real Fintype ComplexOrder WeilData Space Splitting AutChar HeckeChar Lagrangian G
  Complex

attribute [-simp] Matrix.coe_units_inv

open ENNReal Set MonoidHom Int Classical Subsingleton
variable {E n m p} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] [Fintype p] {s t}
  {S : Space E n s} (T : Space E m t) (P : CompleteSplitting S p)

attribute [local simp] radicalElt_mul_kAdelic levi_mul_kAdelic Matrix.mul_assoc _root_.zpow_add
  dyadicDiag mul_assoc

@[local simp] lemma radicalElt_eq_conj_levi a b : P.radicalElt 0 (a.1 * (b * a.1ᴴ)) =
    MulAut.conj (P.levi (a, 1)) (P.radicalElt 0 b) := by simp [↓P.levi_conj_radicalElt]

attribute [local simp↓ ←] radicalElt_zero_mul Matrix.map_mul

