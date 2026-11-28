import New.Rows.GluedFormTheta
import New.Seesaw.BesselGeneric
import New.Selmer.LevelPlacesChosen
import New.Exchange.OneSquare
import New.Exchange.CostOfSquares
import New.Exchange.GridMove

/-! Set-up for this proof: general results applied to the objects of this proof.

Set-up for this proof: size bookkeeping for the data of this proof.

Part of: Each ratio of Hecke values repays one direction (see New.Rows.HeckeValueHeight).

This file: Crude exponential bounds for conjugates of cleared L-values. Integrality and size bounds
pass through translation and projection to good types. Integral invariant vector that reads the
coefficient of a monomial in given rows. -/

open Nat Fint Fintype Function PolyRep Ideal LValueData Matrix MvPolynomial AuxPair LevelPlaces Real

attribute [-simp] map_nablaBasis

attribute [local simp↓] Finsupp.prod_mapDomain_index_inj Injective.eq_1 coeff_map rename_monomial
  fockPairing_monomial fockPairing_rowSubst diagramWeight mem_nabla mul_pow pow_add borelMul
