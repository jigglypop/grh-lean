import Lib.Weil.Unramified.UniformiserScalar
import Lib.Weil.DualPair.PairSumNegation
import Lib.Weil.Lift.Arrow

/-! Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Eichler commutation relation of Hecke polynomials through theta lifts at split places. -/


open Matrix Fintype WeilData AutChar HeckeChar Valued Space G CharUnramifiedAt
open Finset hiding card

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [Fintype m] {w} [AddCommGroup W]
  [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k}
  (hk : card m = card n + k) (ha : CharUnramifiedAt a.baseChange.finPart w) (hb :
  CharUnramifiedAt b.baseChange.finPart w) (hw : w.IsSplit)

lemma FinPlace.q_eq_sqrt_sq : (w.q : ℂ) = √w.q ^ 2 := mod_cast by simp

lemma CharUnramifiedAt.apply_locFullIdele {χ} (h : CharUnramifiedAt (finPart χ) w) x :
  χ.1 (locFullIdele w x) =
  χ.atUnif w ^ (-(v x.1).log) := by simpa using! congr($(h.apply_locIdele_eq_zpow x).1)

@[simp] lemma HeckeChar.norm_atUnif (χ : HeckeChar E) w : ‖χ.atUnif w‖ = 1 := Circle.norm_coe _

include ha hw


variable [WeilData E] {s t} {S : Space E n s} {T : Space E m t} {f p}
  (hf : (S.hom T).projOn {w} f = f)
include hb hf

include hk

