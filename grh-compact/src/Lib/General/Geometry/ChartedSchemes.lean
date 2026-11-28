import Lib.General.Geometry.ProperAtlas
import Lib.PadicComparison.Descent.VDescent
import Lib.PadicComparison.Crystalline.TestGenericFibre

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

Part of: Faltings' toric towers and their Koszul complexes (known result; see
Lib.PadicComparison.ToricTower.CrystallineLines).

This file: Bijectivity of a comparison defines a closed class; charted schemes (`IsCharted`). -/

open CategoryTheory Functor AlgebraicGeometry


variable {C C' D} [Category C] [Category C'] [Category D] {F F'} (c : Comparison F F') {ψ : C ⥤ D}
  {ψ' : C' ⥤ D} (η : ψ' ⟶ c.φ ⋙ ψ)

/-- Y is charted over the R-algebra k: some subfunctor of the functor of points of Y on
k-algebras satisfies `IsCharting`. -/
class IsCharted {R} (Y : Over (Spec R)) k [CommRing k] [Algebra R k] where
  exists_isCharting : ∃ V, @IsCharting k _ (algPointsOf k R Y) V
