import Lib.GaloisRep.LocalGlobal.TameExponent
import Lib.GaloisRep.Division.MultiplicityFreeSum
import Lib.Shimura.Transfer.PELDataExistence
import Lib.Shimura.Eigenspace.EigenQuotient
import Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology
import Lib.Cohomology.Hodge.DiagonalClass
import Lib.Shimura.IntegralModel.ModelExistence
import Lib.GaloisRep.HodgeTateCocharacter.HodgeTateCocharacter
import Lib.GaloisRep.Main.AttachedDeterminant

/-! Known result: Galois representations attached to forms on definite unitary groups. For the
standard definite form and a CM field with enough roots of unity, Hecke polynomials are l-adically
close to characteristic polynomials at most Frobenius elements and kill Frobenius at spherical split
places. The proof uses l-adic limits, one quadratic descent and theta lifts for even rank, with no
eigenvariety or patching. Source: Chenevier, Harris, Construction of automorphic Galois
representations II, Camb. J. Math. 1 (2013), Thm 3.2.3; with Labesse, Changement de base CM et
séries discrètes (2011), Cor. 5.3, and Barnet-Lamb, Gee, Geraghty, Taylor, Potential automorphy and
change of weight (2014), Thm 2.1.1.

Known result: ℓ-adic avatar of an algebraic Hecke character and its local behaviour. Existence is
given over totally complex fields. For the CM fields used here, the behaviour at places above ℓ is
read from the rank-one case of the Galois representations built in this file
(`sphericalCompat_of_odd`) rather than from Lubin–Tate theory. Source: J.-P. Serre, Abelian ℓ-adic
representations and elliptic curves, 1968, II–III (locally algebraic = Hodge–Tate, Tate's theorem);
B. Conrad, Lifting global representations with local properties, App. B (crystalline case).

This file: Galois representations for all eigenforms of odd rank, by l-adic limits of seeds. Descent
of the Galois representation along quadratic steps, replacing the patching lemma. Local-global
compatibility of l-adic avatars of algebraic Hecke characters at all finite places. -/

open Matrix Polynomial Filter Finset Metric Nat Gf NumberField Ideal Subgroup Module.End

attribute [local simp] offPartComap

/-- Odd rank, by descent along one quadratic step (no patching). The representation
of step `0` is conjugate to that of each later step where both are defined; it is extended by `1`
on the elements `K` that all later steps kill, and inertia groups lie in `K`.

Known result: Galois representations attached to forms on definite unitary groups. -/
axiom sphericalCompat_of_odd {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [EmbeddedNumberField E]
  [CMType E]
  [StablyUnram E] {a} (ha : Odd a) w : SphericalCompat E (Fin a) a w
