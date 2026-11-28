import Lib.Cohomology.ProjectiveLine.LineChernClass

/-! Part of: Comparison of cohomology theories by duality: a diagonal kernel on products of P¹
(known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).

This file: Integration along P¹, natural operations, retract argument with the diagonal kernel on
(P¹)^d. -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section


open CategoryTheory Fin TotalH Functor.Elements Finsupp
open Function hiding comp comp_id id_comp
set_option backward.isDefEq.respectTransparency false
variable {C C' D} [Category C] [Category C'] [Category D] {ℓ A} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {M : TorsionCoeff g} {S F : AbFunctor C} (φ : C' ⥤ C) (ψ : D ⥤ C') (x :
  TotalH S F)

variable (h : M.HasLineFormula) {φ} {M' : TorsionCoeff (φ ⋙ g)} (β : φ ⋙ M.F ⟶ M'.F)

namespace TorsionCoeff.HasLineFormula

end TorsionCoeff.HasLineFormula

/-- A theory along g with morphisms b_i to its coefficient from the locally constant ℤ/ℓ-valued
functions, such that it and `Theory.locallyConstant` satisfy the projective line formula. -/
structure ComparedTheory (g : C ⥤ TestOver A) extends Theory g where
  I : Type
  b : I → H (restrictAlong g Theory.locallyConstant.F) F 0
  line_formula : toTorsionCoeff.HasLineFormula
  line_formula_const : Theory.locallyConstant (A := A).HasLineFormula

variable (A) in
/-- A functor g from some category to tests over A, a theory along g satisfying the projective
line formula, and d compatible points of P¹ over the rings g(c). -/
structure LineStage d where
  {C : _} [category : Category C] {g : C ⥤ TestOver A}
  Θ : Theory g
  line_formula : Θ.HasLineFormula
  points : (ringOf g ⋙ projLinePow (Fin d)).sections

attribute [instance] LineStage.category

/-- Operations with d parameters: additive maps from total Ext(N∘g, Θ) to total Ext(N'∘g, Θ),
for every g, theory Θ with the projective line formula and section of (P¹)^d, commuting with
comparisons along functors. -/
structure NaturalOp d (N N' : AbFunctor (TestOver A)) where
  app (t : LineStage A d) : TotalH (t.g ⋙ N) _ →+ TotalH (t.g ⋙ N') t.Θ.F
  naturality : ∀ {C} [Category C] (t : LineStage A d) (φ : C ⥤ _) (Θ : Theory (φ ⋙ t.g)) l b x,
    mapThenComp (restrictAlong φ) b (app t x) =
    app ⟨Θ, l, φ.sectionsPrecomp t.points⟩ (mapThenComp _ b x)

variable {N N' : AbFunctor (TestOver A)} {d ι} [Fintype ι]

namespace ComparedTheory

variable (D : ComparedTheory g) {m} (I : IdealFamily (ringOf (testOfPoint A (projLinePow (Fin m)))))

/-- For N on tests over A: total Ext(N, L) is finite, L the locally constant ℤ/ℓ-valued
functions, and the b_i identify ⊕_i Ext(N, L) with total Ext(N∘g, F), F the coefficient of
D. -/
def IsGood N := IsLerayHirschBasis D.b N ∧ Finite (TotalH N (locConstAlong (𝟭 _)))

