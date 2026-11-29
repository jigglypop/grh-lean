import Lib.SiegelWeil.RallisInner.SharpData
import Lib.ClassField.HeckeCharacter.LevelModulus
import New.Exchange.EqualRankValue

/-! Lift then descent is proportional to descent then lift. Between forms on two unitary groups,
passing up through a larger group or down through a smaller one by theta lifts agrees on matched
ramified data, up to the L-value constant of the exchange theorem and a possibly zero factor free of
the twist, and this moves lifts past each other in chains. The seesaw principle and a rank-one
exchange of periods are known. Related work: Kudla, Seesaw dual reductive pairs, 1984; Chan, Period
identities of CM forms on quaternion algebras, 2020; He, Compositions of theta correspondences,
2005.

This file: Up-then-down and down-then-up theta lifts agree on partner data up to L-values. -/

attribute [-simp] Space.θ_apply


open MeasureTheory Matrix Fintype Space WeilData
variable {E n n' n₁ n₂} [Field E] [CMType E] [Fintype n] [Fintype n'] [Fintype n₁]
  [Fintype n₂] {s s' s₁ s₂} (A' : Space E n s) {A : Space E n' s'} {U₁ : Space E n₁ s₁}
  {U₂ : Space E n₂ s₂}

variable [WeilData E] (A U₁ U₂)

