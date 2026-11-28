import Lib.PadicComparison.Crystalline.TestGenericFibre

/-! Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Relative ring B_dR+/ξ² on p-adic tests as square-zero extension of the generic fibre. -/

noncomputable section

attribute [local instance 2000] Algebra.toSMul Algebra.toModule Algebra.FormallyEtale.of_isSeparable
attribute [-simp] mul_eq_zero isUnit_map_iff


open CategoryTheory Function Ideal WittVector Algebra IsLocalization RingHom PadicTest Functor
  CommAlgCat Quot FormallySmooth FormallyUnramified

/-- The field k has characteristic zero and comes with an embedding in Q̄_p, the algebraic
closure of ℚ_p, for the fixed prime p. -/
class EmbeddedInQpBar (p : outParam ℕ) (k : outParam Type) [Field k] extends
  ThePrime p, Algebra k (PadicAlgCl p), CharZero k

section

variable {p} [ThePrime p] (c : PadicTest)

namespace PadicTest

/-- The structure map ℂ_p → R[1/p], defined through a choice. -/
instance algebraGenericRing : ∀ c : PadicTest, Algebra ℂ_[p] c.GenericRing :=
  (@exists_eq _ (map _ ·.structureMap (powers_le_comap_powers p _) |>.toAlgebra)).choose

/-- For a p-adic test c with ring R, the structure map ℂ_p → K = R[1/p]. -/
def structMap := algebraMap ℂ_[p] c.GenericRing

lemma structMap_coe x : c.structMap x.1 = algebraMap _ _
  (c.structureMap x) := by simpa +instances [structMap, algebraGenericRing] using! map_eq ..

instance : IsScalarTower OC ℂ_[p] c.GenericRing := .of_algebraMap_eq (c.structMap_coe · |>.symm)

/-- For a p-adic test with ring R, the map W(R^♭)[1/p] → R[1/p] obtained from Fontaine's map θ:
W(R^♭) → R by inverting p. -/
def thetaGeneric : Localization.Away (p : WittVector p c.TiltRing) →+* c.GenericRing :=
  map _ (fontaineTheta c.ProdRing p) (powers_le_comap_powers p _)

lemma thetaGeneric_algebraMap_ainf a : c.thetaGeneric (algebraMap _ _ a) =
  c.structMap (theta a) := by erw [map_eq, fontaineTheta_map_tiltMap, structMap_coe]

/-- For a p-adic test with ring R, the quotient W(R^♭)[1/p]/(ker θ)², where θ: W(R^♭)[1/p] →
R[1/p]. -/
abbrev Thickening := _ ⧸ ker c.thetaGeneric ^ 2

/-- For a p-adic test with ring R, the ring map W(R^♭)[1/p]/(ker θ)² → R[1/p] induced by θ. -/
def thickeningProj := Ideal.Quotient.lift (ker c.thetaGeneric ^ 2) _ (pow_le_self (by simp))

instance isLocalization_generic {S} [CommRing S] (f : S →+* c.ProdRing) :
  IsLocalization (.map f (.powers ↑p)) c.GenericRing := by simp; infer_instance

lemma thetaGeneric_spec : Surjective c.thickeningProj ∧ ker c.thetaGeneric =
  span {algebraMap _ _ xi} := ⟨(surjective_lift _).2 (map_surjective_of_surjective _ _ _
  fontaineTheta_surjective_of_isAIC), by simp [thetaGeneric, ker_map]; rfl⟩

/-- For a p-adic test with ring R, the kernel of the map π₀: W(R^♭)[1/p]/(ker θ)² → R[1/p]
induced by θ has square zero. -/
lemma ker_thickeningProj_sq :
  ker c.thickeningProj ^ 2 = ⊥ := by simp [thickeningProj, ker_quotient_lift, ← Ideal.map_pow]

/-- For a p-adic test with ring R there is a unique ℤ_p-algebra map ρ: Q̄_p → W(R^♭)[1/p]/(ker
θ)² lifting the map Q̄_p ⊂ ℂ_p → R[1/p] along θ. -/
lemma existsUnique_lift_thickening : ∃! ρ : PadicAlgCl p →ₐ[ℤ_[p]] _, ∀ z, c.thickeningProj (ρ z) =
  c.structMap z := let := restrictScalars ℤ_[p] ℂ_[p] c.GenericRing
  have := (FormallyEtale.of_isLocalization (nonZeroDivisors ℤ_[p])).comp _ ℚ_[p] (PadicAlgCl p)
  existsUnique_of_exists_of_unique ⟨_, liftOfSurjective_apply ⟨.comp _ (algebraMap ..), by tauto⟩
    ⟨_, (IsScalarTower.algebraMap_apply _ Ainf c.Thickening · ▸ (thetaGeneric_algebraMap_ainf
    ..).trans (congrArg _ ((OC.toPadicIntAlgHom _).2 _)))⟩ c.thetaGeneric_spec.1 ⟨2,
    c.ker_thickeningProj_sq⟩⟩ (ext' _ ⟨2, c.ker_thickeningProj_sq⟩ · · <| by simp [·, ·])

/-- For a p-adic test with ring R, the unique ℤ_p-algebra map Q̄_p → W(R^♭)[1/p]/(ker θ)²
lifting the structure map Q̄_p → R[1/p] along θ, packaged with its uniqueness. -/
@[instance_reducible]
def uniqueLift := ((unique_subtype_iff_existsUnique _).2 c.existsUnique_lift_thickening).some

variable {c d} (f : c ⟶ d)

/-- For a morphism of p-adic tests with rings R, R', the induced ℂ_p-algebra map R[1/p] →
R'[1/p]. -/
def mapGeneric : c.GenericRing →ₐ[ℂ_[p]] d.GenericRing := ⟨map _ f.1 (powers_le_comap_powers p _),
  fun _ ↦ by
  simp +instances [algebraMap_toAlgebra, algebraGenericRing, IsLocalization.map_map]; congr
  exact f.comp_algebraMap⟩

/-- For a morphism of p-adic tests, the induced ring map between the quotients W(R^♭)[1/p]/(ker
θ)². -/
def mapThickening : c.Thickening →ₐ[Ainf] d.Thickening := quotientMapₐ _ ⟨map _ (_ :
  WittVector p c.TiltRing →+* WittVector p d.TiltRing) (powers_le_comap_powers p _),
  ((map_eq ..).trans <| congrArg _ <| ((tilt ⋙ wittFunctor).map f).1.2 ·)⟩
  (by simp [thetaGeneric_spec, span_singleton_pow, -AlgHom.coe_mk])

lemma thickeningProj_mapThickening : ∀ x, d.thickeningProj (mapThickening f x) =
  mapGeneric f (c.thickeningProj x) := ind fun x ↦ show d.thetaGeneric _ = mapGeneric f
  (c.thetaGeneric _) by simp [thetaGeneric, mapGeneric, IsLocalization.map_map, RingHom.comp,
  fontaineTheta_map_tiltMap, tilt, wittFunctor]

/-- The functor sending a p-adic test with ring R to R[1/p], as a ℂ_p-algebra. -/
def genericAlg : PadicTest ⥤ CommAlg ℂ_[p] := .mk _ (ofHom <| mapGeneric ·) (fun _ ↦
  hom_ext (AlgHom.ext map_id)) (by aesop (add simp [mapGeneric, IsLocalization.map_map]))

end PadicTest

/-- The coefficient on p-adic tests sending a test with ring R to the additive group of R[1/p]. -/
abbrev genericCoeff := moduleCoeff (asModules genericAlg)

end

variable {p k} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

instance : Algebra k ℂ_[p] := .restrictScalars k (PadicAlgCl p) _

instance : CoeffAction k genericCoeff := ⟨CoeffAction.act.comp (algebraMap k ℂ_[p])⟩

/-- For a field k with an embedding in Q̄_p, the functor sending a p-adic test with ring R to
R[1/p], as a k-algebra. -/
def genericOver := genericAlg ⋙ restrictAlg k _

instance : Algebra k c.Thickening := (c.uniqueLift.1.1.1.1.comp (algebraMap ..)).toAlgebra

/-- For a field k embedded in Q̄_p, the functor sending a p-adic test with ring R to
W(R^♭)[1/p]/(ker θ)², a k-algebra through the lift of `PadicTest.existsUnique_lift_thickening`. -/
def thickeningOver : PadicTest ⥤ CommAlg k := by
  refine ⟨(.of k ·.Thickening), fun {c d} f ↦ ofHom ⟨mapThickening f, fun _ ↦ congr($(d.uniqueLift.2
    ⟨.comp ((mapThickening f).restrictScalars _) _, ((thickeningProj_mapThickening f _).trans <|
    c.uniqueLift.1.1.2 · ▸ (mapGeneric f).2 _)⟩).1 _)⟩, ?_, ?_⟩ <;> intros <;> ext ⟨⟩ <;>
    congrm ⟦?_⟧ <;> simp; exacts [map_id _, .symm (IsLocalization.map_map ..)]

namespace thickeningOver

