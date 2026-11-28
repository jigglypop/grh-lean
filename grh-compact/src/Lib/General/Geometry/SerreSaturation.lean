import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.Shimura.ThetaGroup.ThetaStructure

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Serre: sections of high powers of a very ample bundle are forms. -/


open MvPolynomial AlgebraicGeometry Scheme CategoryTheory MorphismProperty Filter Set Submodule
  LineBundle Spec Limits.pullback
attribute [-simp] pull_opens pull_transition
variable {k F ι} [CommRing k] [IsNoetherianRing k] [Finite ι]

