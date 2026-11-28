import New.Curve.LiveSum
import New.Seesaw.AdmissibleComb
import New.Rows.StackedDeterminants

/-! Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).

Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Function mod m names an admissible sum of vacuum translates, with explicit denominator.
Integrally scaled vacuum and the module of standard data at p. Scaled vacuum has integral values
with bounded conjugates; some value is non-zero. -/

open Ideal Fintype Int Modulus NumberField

/-- The scaling factor κ₀ of the vacuum: the number c chosen from
`Parameters.exists_isJetConjugate_generator` for s and the standard space of rank one. -/
noncomputable def Parameters.vacuumScale P s :=
  (((exists_isJetConjugate_generator P).choose_spec s).choose_spec (stdSpace _ Unit)).1.choose

variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)

/-- The scaled vacuum θ° = κ₀^n·vac of V, with n the rank of V. -/
noncomputable def Parameters.intVacuum := P.vacuumScale s ^ card n • V.vacElem

/-- The scaling factor κ₀ of the vacuum, attached to the parameters P and s, is nonzero. -/
@[simp] lemma Parameters.kappa₀_ne_zero P s : vacuumScale P s ≠ 0 := by grind [vacuumScale]

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Space (Parameters.E P s) n ε} [V.IsStd]

open algebraMap
