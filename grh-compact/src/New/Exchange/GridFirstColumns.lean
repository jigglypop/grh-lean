import New.Exchange.OneSquare
import New.Exchange.CostOfSquares
import New.Exchange.GridMove

/-! Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).

This file: Twist-free restriction projected to level g; periods under translation; index ratios. -/
seal Finset.univ Finset.sum Finset.prod

open Finset Equiv Fintype Function Ideal MatMul Matrix MulAction LevelPlaces Pointwise Space
  Ideal.Quotient

variable {P} (D : Data P) (ϑ : D.MFoldTwist)

namespace Data

instance : IsLocalHom (reduceToTriangle ϑ false) :=
  ⟨Quot.ind fun _ h ↦ ((isUnit_mk_pow_iff_isUnit_mk _ (NeZero.ne D.b₁)).2 h).map
  (factor (by simp [levelModulus, mul_pow, mul_mono, pow_le_self NeZero.out, Bool.cond_false,
    -Bool.cond_eq_ite]))⟩

variable {D ϑ} {g : ∀ p, GL (D.NodeIndex p) (gridModulus ϑ).ResRing} (h : ∀ z,
  g (z, 0, D.m) = 1) (D' : Data P)

