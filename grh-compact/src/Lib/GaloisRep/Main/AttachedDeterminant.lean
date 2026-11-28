import Lib.ClassField.HeckeL.AutCharLFunction
import Lib.PadicHodge.Characters.UnramifiedPeriods
import Lib.ClassField.Grunwald.Grunwald
import Lib.GaloisRep.BaseChange.BaseChangeEigenchar
import Lib.Weil.DualPair.PairSumNegation

/-! Known result: Grunwald–Wang theorem in prime exponent. It is proved here for prime exponent over
a totally complex field, and the character also agrees with the given one on units at all primes of
degree above one. A CM extension of prime degree with prescribed tame completion at a split place
follows. Source: Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an
effective version, arXiv 1401.0389 (2014).

Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Field cut out by χχ^c is CM of prime degree, with norm-detecting character. CM extension
of prime degree with prescribed tame completion at a split place. Auxiliary quadratic CM extension
containing imaginary quadratic field, split at given places. Local properties descend from the
base-changed form's representation to the original one. Determinant of an attached Galois
representation is the avatar of the twisted central character. -/

section

open NumberField Ideal Algebra ComplexEmbedding Subgroup QZChar QZ FractionalIdeal RingOfIntegers
section
variable {E} [Field E] [EmbeddedNumberField E] [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- The extension of the CM field E inside Ω cut out by the character g ↦ χ(g) + χ(g^c), that
is, the fixed field of its kernel. -/
noncomputable abbrev QZChar.stepField := fixedFieldOf (ker (symmetrise χ))

instance : IsCMField (stepField χ) := isCMField_of_forall_exists_conj E fun y ↦ ⟨⟨_, (cmConj_cmConj
  _ ▸ congr(cmConj $(y.2 ⟨_, add_eq_zero_symm <| congr(χ.1 $(conjGal_conjGal _) + _).trans ·.2⟩)))⟩,
  (lift_comp_algebraMap Ω · ▸ let J := lift Ω _; (exists_smul_emb_eq _ (J.comp cmConj) (star J) (by
    ext; simpa using map_star_complex (J.comp _) _)).rec fun g h ↦ (y.2 ⟨g, map_mul_eq_one (toHom χ)
    (mul_eq_one_symm (by ext; simp_all [← J.injective.eq_iff, conjGal]))⟩ ▸ h y :))⟩

end

open InfinitePlace in noncomputable instance {E} [Field E] [EmbeddedNumberField E] [CMType E]
    (χ : QZChar Gal(Ω/E)) : CMOver E (stepField χ) where
  Φ u := let e := u.embedding
    ite (e.comp (algebraMap ..) = Φ (u.comap (algebraMap E _))) e (star e)
  mk_Φ := by aesop
  mem_type_iff := by grind [embedding_mk_eq, Φ_eq_or, comap_mk, conjugate_comp, star_star]

variable {E} [Field E] [EmbeddedNumberField E] [IsCMField E] (χ : QZChar Gal(Ω/E))

instance [h : StablyUnram E] : StablyUnram (stepField χ) :=
  ⟨_, h.1.choose_spec.map_of_injective (algebraMap ..).injective⟩

open IsDedekindDomain HeightOneSpectrum Nat ZMod decompGroup QuadField algebraMap

attribute [local simp] QZChar.comap mul_mem_right mul_mem_left two_smul neg_eq_self NeZero.ne

end

open Finset Matrix Fintype Filter Representation

attribute [local simp] smul_smul map_smul' _root_.zpow_mul scalarFin coe_divStar
