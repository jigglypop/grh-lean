import Lib.GaloisRep.WeightCongruence.WeightCongruence
import Lib.ClassField.Places.Conjugation

/-! Part of: Grunwald–Wang theorem in prime exponent (known result; see
Lib.GaloisRep.Main.AttachedDeterminant).

This file: Grunwald's theorem in prime exponent over a totally complex field; symmetrised
characters. -/

open Subgroup

variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

variable [NumberField.IsCMField E] (χ : QZChar Gal(Ω/E))

/-- For a character χ of the absolute Galois group of a CM field, the character g ↦ χ(g) +
χ(g^c), g^c the conjugate of g by complex conjugation (`conjGal`). -/
noncomputable abbrev QZChar.symmetrise := χ + comap ⟨_, continuous_conjGal⟩ χ

/-- For a ℚ/ℤ-valued character χ of Gal(Ω/E), the character exp(2πi χ∘Art) of the finite ideles
of E. -/
noncomputable abbrev QZChar.ideleChar := QZ.expUnit.comp ((abelianLift χ).comp (artinMap _))

