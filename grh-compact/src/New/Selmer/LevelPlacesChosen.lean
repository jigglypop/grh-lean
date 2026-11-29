import Lib.GaloisRep.Main.AvatarCompatibility
import New.Exchange.TriangleLevelExponent

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Also holds known results stated on this proof's data: ℓ-adic avatar of an algebraic Hecke character
and its local behaviour (known result; see Lib.GaloisRep.Main.AvatarCompatibility).

This file: Avatars of algebraic characters: conjugate duality, inertia action; names for Galois
group and places. Apt tuples sit at chosen places; distinct N-th roots of
unity in ℚ̄_ℓ are at least ‖N‖ apart. -/

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]

/-- An embedding `E → ℚ(μ_cond) ⊆ ℚ̄`, fixed once and for all. -/
noncomputable instance : UnramCMField D.E :=
  {((cycloField _).val.comp P.toCycloField).toAlgebra with}

/-- The absolute Galois group of the field E of the data D: automorphisms of an algebraic
closure of E fixing E. -/
abbrev AbsGal := Gal(Ω/D.E)

/-- The set of finite places of E above one of the two primes g₀, g₁ of the data. -/
def placesAboveG := {v : FinPlace D.E | ∃ i, ↑(D.g i) ∈ v.1}

/-- The finite set of places of E that divide ℓgN, where g = g₀g₁ and N is the level of the
data. -/
noncomputable def badPlaces := (finite_natCast_mem (K := D.E) (ℓ * (D.gProd * D.N))).toFinset

@[grind .] lemma placesDividing_union_subset_badPlaces w : w ∈ placesDividing _ ℓ ∪ placesAboveG D →
  w ∈ badPlaces D ℓ := by
  simp_all [badPlaces, placesAboveG, placesDividing, Data.gProd, w.2.mul_mem_iff_mem_or_mem, or_imp]

variable {D ℓ}

@[simp, grind =] lemma star_mem_placesAboveG {v} : star v ∈ placesAboveG D ↔
  v ∈ placesAboveG D := by simp [placesAboveG]

@[fun_prop] lemma continuous_cycInv : Continuous (cycInv ℓ D.E (PadicAlgCl ℓ)) :=
  continuous_coe_inv.comp continuous_cycCharIn

variable [PadicIso ℓ] {a : AutChar D.E} {e ψ} (h : a.HasWeight e ψ) (k j : ℤ)

/-- The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute
Galois group of E with values in ℚ̄_ℓ. -/
noncomputable def Data.TameChar.invAvatar (ϑ : D.TameChar) : AbsGal D →* PadicAlgCl ℓ :=
  (coeHom _).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar

