import Lib.LocalGL.TaylorWiles.HeckeAlgebra
import New.Trace.LabelRigidity
import New.Selmer.ValueFamilies
import Lib.GaloisRep.BaseChange.BaseChangeLabel
import Lib.Adelic.CuspForms.BaseLevel
import New.Selmer.AptTupleDefs
import Lib.GaloisRep.Main.AvatarCompatibility
import Lib.GaloisRep.LocalGlobal.LocalTranslates
import Lib.Weil.CompactLift.RallisFormula
import Lib.GaloisRep.BaseChange.ParahoricColumns

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: An auxiliary pair with apt labels c gives a `BaseLevel` of forms containing the image of
the idempotent of c. -/
seal Finset.univ Finset.sum Finset.prod

open Space

attribute [-simp] Set.Sum.elim_range


