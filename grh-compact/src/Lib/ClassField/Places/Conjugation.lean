import Lib.ClassField.Places.SelmerDefs
import Lib.ClassField.Global.Avatars

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Complex conjugation on Galois group, places, Frobenius, inertia; anticyclotomic
characters locally. -/


variable {ℓ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

@[simp, grind =] lemma star_mem_placesDividing {T} : star v ∈ placesDividing E T ↔
  v ∈ placesDividing E T := by simp [placesDividing]

/-- The element g if b is true, and g^{−c} = (g^c)⁻¹ if b is false. -/
noncomputable def idOrConjInv := cond b g (conjGal g)⁻¹

@[simp] lemma conjGal_conjGal : conjGal (conjGal g) = g := by ext; simp [conjGal]

lemma cmConj_conjGal_smul x : cmConj.toRingHom (conjGal g • x) = g • cmConj.toRingHom x :=
  cmConj_cmConj _

@[fun_prop] lemma continuous_conjGal : Continuous (conjGal (E := E)) :=
  continuous_of_equivariant_emb _ cmConj_conjGal_smul

@[simp] lemma cycChar_conjGal : cycChar Ω ℓ (conjGal g) = cycChar Ω ℓ g :=
  cycChar_eq_of_equivariant ℓ (cmConj_conjGal_smul g)

/-- The conjugate place: the preimage of the valuation subring A of Ω under the chosen complex
conjugation. -/
noncomputable def conjPlace (A : ClosurePlace) := A.comap cmConj.toRingHom

variable {g}

@[simp] lemma conjPlace_conjPlace : conjPlace (conjPlace A) = A := by ext; simp [conjPlace]

lemma IsFrob.conjPlace_conjGal {q} : IsFrob A q g → IsFrob (conjPlace A) q (conjGal g) :=
  map cmConj_conjGal_smul

/-- Let E be a CM field, g in Gal(Ω/E) and c the chosen complex conjugation. Then g^c = cgc lies
in the inertia group of the conjugate place of A if and only if g lies in the inertia group
of A. -/
@[simp] lemma conjGal_mem_inertiaGroup_iff : conjGal g ∈ inertiaGroup _ (conjPlace A) ↔
  g ∈ inertiaGroup _ A := ⟨(by simpa using! ·.conjPlace_conjGal), .conjPlace_conjGal⟩

omit [NumberField.IsCMField E] in
lemma cycChar_eq_one_of_mem_inertiaAbove : g ∈ inertiaAbove (placesDividing E ℓ)ᶜ →
  cycChar Ω ℓ g = 1 := by grind [inertiaAbove, cycChar_of_mem_inertiaGroup,
  IsPlaceOver.valuation_natCast_eq_one_iff, placesDividing]

variable {C} [CommMonoid C] {S I} {χ : Gal(Ω/E) →* C} (h : IsFromU1 S I χ)
include h

