import Lib.Adelic.CuspForms.SmoothFormPairing
import Lib.GLn.SchurModule.SchurOrthogonality

/-! Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: Algebraic modular forms: invariant inner product, finite dimension per level. -/

open Submodule Subgroup ComplexOrder

namespace Space

variable {E n} [Field E] [Fintype n] [CMType E] (V : Space E n 1) (κ)

/-- For an open subgroup K of the finite adelic points and a character χ of K, the forms of
weight κ on a positive definite V on which K acts through χ form a finite-dimensional
complex vector space. -/
lemma finite_formTranslation_levelSpace {K : Subgroup _} (hK : K.IsOpen) (χ : K →* ℂ := 1) :
  Module.Finite ℂ (levelSpace (V.formTranslation κ) K χ) :=
  @finiteDimensional_of_le _ _ _ _ _ _ _ (finite_levelSpace_smoothFormRep (H := .of_le
  inf_le_right (hK.and isOpen_Kf)) (χ := χ.comp (inclusion inf_le_left))) fun _ h k ↦ h ⟨k, k.2.1⟩
