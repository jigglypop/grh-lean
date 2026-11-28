import New.Rows.RowVolume
import New.Filling.FillingTheorem

/-! Integral comparison forms seeing the twist through one number. There are forms on a definite unitary group, integral off the twist's conductor, short when untwisted and orthogonal as the congruence bound requires, whose descents to U(W_j) detect all good forms and see the twist only through one number made of Hecke L-values, and they cancel a lift's unknown volume. Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in low rank. Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of Petersson norms, 2006. -/

noncomputable section


open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
variable {P} {D : Data P} (j : D.LiftIndex)
seal Subgroup.one levelSpace weylGauge

/-- The value space of forms on V°: complex functions on the chosen standard fillings of shape
k⁻ of the j-th auxiliary pair, later normed by their Gram matrix. -/
@[implicit_reducible] def SmallFormValues :=
  WeylIndex D.SmallIndex (untwistedAuxPair j).colsMinus → ℂ

instance : NormedAddCommGroup (SmallFormValues j) := Matrix.toNormedAddCommGroup _ weylGram_posDef

instance : InnerProductSpace ℂ (SmallFormValues j) := .ofCore (F := _ → ℂ) _

instance : Module.Finite ℂ (SmallFormValues j) := .pi

/-- The space of tables: families of coordinate vectors of weight k⁻ on V°, indexed by a choice
in `Data.MemberIndex` and a class of the principal level ϖ². -/
abbrev Data.Tables := PiLp 2 fun _ : MemberIndex j × D.SmallClasses ↦ SmallFormValues j

variable (ϑ : D.Twist)

attribute [local simp] apply_eq_evalForm map_classSum levelOf_le_Kf classSum
attribute [-simp] star_smul sum_ite_irrel ite_smul Sum.elim_inl isUnit_map_iff
