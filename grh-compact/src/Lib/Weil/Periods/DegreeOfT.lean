import Lib.Weil.Periods.FiniteBesselGroup

/-! Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

This file: Minus the additive valuation, −ord_w, of a finite idele. The base point T: degree,
invariance modulo degree zero, T*T equals the shift. -/

/-- For a finite idele x, the integer −ord_w(x): the logarithm of its multiplicative valuation
at w, equal to −1 on a uniformiser. -/
noncomputable def ideleLogVal {E} [Field E] [NumberField E] (x : (𝔸f E)ˣ) w :=
  (Valued.v (x.1 w)).log

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

attribute [local simp] HasDegreeGe Grading.stringMap Grading.mem_besselGroup_iff entrywise

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s ε ε' N} {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s) {Y' :
  Grading V' N X' (s - 1)}

omit [Fintype X] [Fintype X'] in
lemma Grading.hasDegreeGe_neg_one_stringMap : HasDegreeGe Y'.gradeOf Y.gradeOf (-1)
  (Y.stringMap Y') := by simp [reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv]; lia
