import Lib.Adelic.CuspForms.BaseLevel

/-! Part of: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers (known
result; see Lib.LocalGL.TaylorWiles.AuxPlaceOperators).

This file: Algebra of scalar systems preserving integral forms, its action and closedness. -/

open Gf LinearMap Module Submodule

variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  {n} [Fintype n] {V κ c} {D : BaseLevel (n := n) V κ c} {J} [Finite J] {L : J →
  FinPlace E} (t : D.Eigensystem L → PadicAlgCl ℓ)

namespace BaseLevel

instance : FiniteDimensional ℂ (D.formsOfLevel L) := have ⟨_, χ, o, H⟩ := D.exists_level
  .of_fg ((Finite.iff_fg.1 (V.finite_formTranslation_levelSpace κ (o.and isOpen_levelOf)
    (χ.comp (Subgroup.inclusion (inf_le_left (b := levelOf L ⊥)))))).of_le fun f h ⟨k,
    a⟩ ↦ congr(V.formTranslation κ $(k.ext (k := componentOn n D.S k
    * componentOn n (.conjClosure D.S)ᶜ k) (by simp; grind)) f).trans (.trans (by aesop) (H h.1 _)))

noncomputable instance : Fintype (D.Eigensystem L) := Set.Finite.fintype
    (LinearIndependent.of_comp (formsOfLevel L).subtype (v := (⟨_, ·.2.choose_spec.1.2⟩))
    (Isotypic.iSupIndep_val.linearIndependent _ (·.2.choose_spec.1.1) (·.2.choose_spec.2))).finite

