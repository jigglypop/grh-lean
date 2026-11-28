import New.Exchange.LValueRatio
import New.Seesaw.NamesAtSplitLevel
import New.Curve.IntegralVacuum
import New.Data.ChosenPlaceLevels

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: the primes of E dividing π; the levels on the spaces X_j; columns, that is, algebraic
forms on X_0 (not the columns of a Young diagram, nor `IsColumn`); branching and restriction from
X_m to Y_m. -/

noncomputable section

open Matrix Finset Subgroup Ideal Fintype

namespace Data

variable {P} (D : Data P) (j) {w}
attribute [local grind] κ keptColumns lastEntry n reducedHalfGap

@[simp] lemma π_ne_zero : D.π ≠ 0 := by grind [π, NeZero.natCast_ne]

/-- The finite set of primes w of E dividing π = `Data.π`, where ππ̄ = N (`Data.π_mul_star`). -/
def piPlaces : Finset (FinPlace D.E) :=
  (finite_factors (span_singleton_eq_bot.ne.2 D.π_ne_zero)).toFinset

lemma mem_piPlaces : w ∈ D.piPlaces ↔ D.π ∈ w.1 := by simp [piPlaces]

protected lemma isSplitLevel_piPlaces : IsSplitLevel D.piPlaces D.N := by grind [IsSplitLevel,
  mem_piPlaces, mem_star_place, v_N_eq_exp_neg_one, π, mul_comm, P.q_eq_of_modEq_one D.N_modEq_one,
  mul_mem_left, P.star_mem_iff D.N_modEq_one _ ⟨1, by simpa using D.π_mul_star⟩]

/-- The number of primes w of E dividing π equals f, the number of infinite places of E. -/
lemma card_piPlaces : #D.piPlaces = D.f := by
  simpa [and_iff_left_of_imp (D.isSplitLevel_piPlaces.natCast_mem _), ← mem_piPlaces] using
                (P.nonempty_infinitePlace_equiv_finPlace D.N_modEq_one (a :=
    D.π) ⟨1, by simp [π_mul_star]⟩).some.cardinal_eq.symm

/-- The level of stage j: elements of the principal level π̄₀π̄₁ on X_j whose last row is
congruent to (0, …, 0, 1) modulo π. -/
def columnLevel :=
  D.chosenLevel (n := D.X j) ⊓ (congruenceGL (Ô _ ∙ algebraMap _ _ D.π) Sum.inr).subgroupOf _

lemma principalLevel_le_columnLevel : principalLevel _ (D.piGBar * D.π) ≤ D.columnLevel j :=
  fun _ h ↦ ⟨D.principalLevel_le_chosenLevel (by simp) h,
  (principalLevel_le_of_dvd (dvd_mul_left ..) h).imp id (by simp)⟩

instance isLevel_columnLevel {j} : IsLevel (D.columnLevel j) := ⟨inf_le_of_left_le levelOf_le_Kf,
  isOpen_mono (principalLevel_le_columnLevel ..) (isOpen_principalLevel (by simp))⟩

lemma card_X : card (D.X j) = D.n j := by simp; grind

lemma classAut_columnLevel_eq_bot : ∀ g, classAut stdRatPoints (D.columnLevel 0) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X])

/-- The space of columns: algebraic forms on X_0 of weight (κ, 0) fixed by the level
`Data.columnLevel` of stage 0. -/
abbrev Column := levelSpace (algFormRep D.κ (D.lastEntry 0)) (D.columnLevel 0)
