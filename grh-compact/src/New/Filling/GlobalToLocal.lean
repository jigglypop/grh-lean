import New.Filling.GlobalSieve
import New.Filling.TopFloor
import New.Filling.AmplitudeSums

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Set-up for this proof: general results applied to the objects of this proof.

Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Dictionary between global data and the places in T; phase sums as local integrals. -/

open Complex Subgroup Classical ComplexOrder ENNReal Function Matrix MeasureTheory SemilocalField
  Set Valued

namespace Filling

attribute [-instance] NumberField.IsCMField.of_isAbelianGalois

attribute [-simp] Filter.eventually_atTop splitGram_eq_ite_oppositeIndex coe_units_inv
  Nat.card_eq_fintype_card Nat.cast_mul
  Sum.forall Unitary.mul_star_self_of_mem inv_mul_cancel₀ star_ofNat

variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))

variable {𝔰 : Shape} (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] (x :
  S.GFin)

/-- F is a standard level on ∏_{w∈T} E_w (3ϱ+6 further hyperbolic pairs, orthonormal part of
size |κ| − 6ϱ − 13) with modulus g, and P has the character `Filling.charOnPlaces`. -/
class IsFillingLevel [P : IntegralPlace (LocProd T)] (F : Level (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
  (S.latMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)) : Prop extends P.IsStdLevel F where
  psi_eq : P.ψ = S.charOnPlaces T
  g_eq : F.g = S.gIdele.map (evalPlaces T)

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

variable [P : IntegralPlace (LocProd T)] {F} [hF : S.IsFillingLevel T F] [hT :
  Fact (↑S.gIdele⁻¹ ∈ integralOff T)] (k l : S.latStabilizer)

variable [WeilData E]

/-- The image of the Bessel subgroup in the finite level group has order |image of
H|·`unipOrder`. -/
axiom card_reducedImage_besselS
    {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [WeilData E] : .card (S.reducedImage besselS) =
  .card (S.reducedImage besselH) * S.unipOrder

