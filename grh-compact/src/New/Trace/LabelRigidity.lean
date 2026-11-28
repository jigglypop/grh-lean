import Lib.GaloisRep.BaseChange.BaseChangeLabel
import New.Selmer.LevelPlacesChosen
import New.Exchange.ChainNorms

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Good forms on different unitary groups have equal traces (see New.Trace.GoodFormTransfer).

This file: A Hecke eigensystem meets at most one primitive cuspidal type at a chosen place. -/

set_option backward.isDefEq.respectTransparency false

/-- For every eigensystem p and every chosen place x over g, at most one primitive label occurs
at x in the p-part of the forms on V (`Data.occurringLabels`). -/
abbrev Data.HasRigidLabels {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) := ∀ p x,
  (D.occurringLabels V p x).Subsingleton
