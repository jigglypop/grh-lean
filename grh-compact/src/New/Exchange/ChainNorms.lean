import New.Exchange.TriangleArrows

/-! Part of: Injectivity and norm of a chain of theta lifts (see New.Exchange.TriangleArrows).

This file: Chain of theta lifts is injective; its inner product and level index count. -/

namespace Data

open Finset Fintype Subgroup LevelPlaces
variable {P} (D : Data P) (ϑ : D.MFoldTwist)
seal dsKernel U

attribute [-simp] Bool.cond_eq_ite
attribute [local simp] Bool.cond_true Bool.cond_false

/-- For forms x, y of level g on U(Y₀), ⟨ι_ϑx, ι_ϑy⟩ = [K₀ : J_m]·d·⟨ux, uy⟩, where J_m = the level
of `Data.lastResLevel` ϑ, d the dimension of the weight on Y_m, u the chain of m weighted lifts
Y₀ → Y_m of the triangle. -/
lemma inner_iotaAtLevel x y : let u := weightedChain (D.triangleOrder false) (D.triLift _) ϑ 0 D.m;
    inner ℂ (D.iotaAtLevel ϑ x) (D.iotaAtLevel ϑ y) = stdLevelIndex (levelOf _ (D.lastResLevel ϑ)) *
    card (WeylIndex (D.Y D.m) D.columnsY) * inner ℂ (u x.1) (u y.1) := by
  rw [LevelForm.inner_eq_petersson (D.spaceY _) D.isHCParam_Y]
  congr <;> simpa [weightedChain, triangleOrder, triangleModulus,
    LevelPlaces.card_GL_levelModulus] using! (D.spaceY _).ofAlgForm_toAlgForm D.isHCParam_Y _

/-- For every twist ϑ whose first m powers are twists, the composite ι_ϑ of the m theta lifts from
U(Y₀) to the definite U(Y_m) is injective on forms of principal level g on U(Y₀).

Proved from the norm formula `inner_iotaAtLevel`. -/
@[simp] lemma iotaAtLevel_injective : Function.Injective (D.iotaAtLevel ϑ) := .of_ker _ fun y e ↦
  (D.exists_isTriangle _).choose_spec.eq_zero_of_weightedChain D.m 0 (by simp) _
  (by simpa [e, -Fintype.card_pi] using! D.inner_iotaAtLevel ϑ y y)
