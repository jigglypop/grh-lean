import Lib.General.LinearAlgebra.Base

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: Separating forms separate U ⊗ V; ultrametric bound on Mx; vanishing via submersion. -/

/-- Let G be entire on a complex Banach space F, and f: E → F strictly differentiable at a with
surjective derivative. If G∘f vanishes near a, then G = 0. -/
lemma eq_zero_of_submersion {E F} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {G f} {f' : E →L[ℂ] F} {a}
    (hG : AnalyticOnNhd ℂ G .univ) (hf : HasStrictFDerivAt f f' a) (h : f'.range = ⊤)
    (h0 : ∀ᶠ x in nhds a, G (f x) = (0 : ℂ)) y : G y = 0 :=
  congr($(hG.eq_of_eventuallyEq analyticOnNhd_const ((hf.map_nhds_eq_of_surj h).ge h0)) y)
