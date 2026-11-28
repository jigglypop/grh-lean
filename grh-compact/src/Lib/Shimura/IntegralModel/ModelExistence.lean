import Lib.Shimura.IntegralModel.UniversalPoints
import Lib.Shimura.ThetaModuli.UniversalFamily

/-! Known result: integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation.
Here the smooth proper base is a closure of theta values with no moduli property, and the congruence
relation at good split places is part of the statement. The covers are reduced projective closures
of tuples of isogenous points, are Galois on points in characteristic zero, and are not claimed
smooth. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties, 2001,
III.4; Kottwitz, Points on some Shimura varieties over finite fields, JAMS 5 (1992), §5.

This file: Integral Kuga-Sato model with Hecke covers and congruence relation exists. -/

open Algebra _root_.RingHom CategoryTheory Classical ReducedClosure UniversalFamily Filter Finset
  Function IsLocalRing NumberField QuotientGroup AlgebraicGeometry.Spec Category

attribute [-simp] sup_of_le_left sup_of_le_right

attribute [local simp] ModuliPoint.act ModuliPoint.isLevelIso_iff QuotientGroup.eq
  ratConj mul_assoc

/-- Given a universal family for D over R (`UniversalFamily`), if the level 𝔑 is neat, β = (1 +
√−d₀)/2 and every safe place is good for D, then for any positive finite number of marked
points there is a model of level 𝔑 over R (`Model`).

Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation. -/
axiom exists_model {E} [Field E] [CMBase E] {d₀} [HasQuadSubfield _ E]
  {R} {D : PEL E} (U : UniversalFamily D R) (hN : IsNeat D.Index D.𝔑) (hβ : D.β =
  algebraMap _ _ (QuadField.c₀ d₀))
  (hG : ∀ w, IsSafe D.𝔑 w → D.IsGoodAt w.1) ν [NeZero ν] : Nonempty (Model D.Index d₀ D.𝔑 ν R)
