import Lib.Cohomology.PointClass.LocusEquations
import Lib.Cohomology.Hodge.GrothendieckSymbol

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Class of a rational point in Hodge cohomology; independence of choices, excision,
sums. -/

open CategoryTheory Classical Function Ideal TrivSqZeroExt relFreeAb

seal H.map

attribute [local simp] Field.toIsField mem_offPoints_iff isOpenSub_offPoints ComesFromPoints

variable {k} [Field k] {X X' d e R R'} {U : Subfunctor X} {g m} {ξ :
  HodgeH (relFreeAb U) d} (a : EtaleChart e X) {z : X (.of k k)}

@[local simp ←] lemma HodgeH.map_comp {N N' M} (α : M ⟶ N') β (x : @HodgeH k _ N d) :
    x.map (α ≫ β) = (x.map β).map α := .symm (H.map_comp ..).symm

@[simp] lemma HodgeH.map_zero {N} : ξ.map (N' := N) 0 = 0 := ((H.mapHom ..).flip ξ).map_zero
