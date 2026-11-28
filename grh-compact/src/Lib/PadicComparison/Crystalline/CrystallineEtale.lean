import Lib.General.Geometry.ChartedSchemes

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline (known
result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: A_max as Frobenius-twisted A_inf-algebra; map from O_C to A_max modulo divided powers.
Étale algebras lift along surjections; étale over perfect is perfect. Crystalline comparison is
bijective on algebras etale over a perfectoid torus. -/

noncomputable section

section

open CategoryTheory Ideal Quotient Amax WittVector Algebra Lift
variable {p} [ThePrime p]

instance : Module.Flat Amax Bcris := by apply_rules +allowSynthFailures [Localization.flat]

/-- An A_inf-algebra structure on A_max satisfying `IsPeriodRingPair` for (A_max, B_max), with the
image of μ divisible by p³ in A_max and a unit in B_max. -/
class CrysPeriodAlgebra extends Algebra Ainf Amax, IsPeriodRingPair p Amax Bcris where
  p_cube_dvd_mu : p.cast ^ 3 ∣ algebraMap mu
  isUnit_mu : IsUnit (ofId _ Bcris (algebraMap mu))

/-- The ring map O_C → A_max/𝔡(A_max) obtained by factoring A_inf → A_max/𝔡(A_max) through
Fontaine's surjection θ: A_inf → O_C. -/
def ocToAmaxModPd [h : CrysPeriodAlgebra] : OC →+* _ ⧸ pdIdeal Amax :=
  .liftOfSurjective _ theta_surjective ⟨algebraMap .., fun _ a ↦ eq_zero_iff_mem.2
  (mem_of_dvd _ (by grw [h.dvd_xi, theta_eq_zero_iff_xi_dvd.1 a]) h.p_mem_pdIdeal)⟩

lemma ocToAmaxModPd_untilt [h : CrysPeriodAlgebra] t : ocToAmaxModPd t.untilt =
  h.algebraMap (teichmuller p t) := theta_teichmuller t ▸ theta.liftOfSurjective_comp_apply ..

end

open Function Algebra RingHom NeZero TensorProduct FormallyUnramified Etale IsLocalization Away
variable {p} [ThePrime p] (C D) [CommRing.{0} C] [CommRing.{0} D] [Algebra C D]

open CategoryTheory ConcreteCategory Ideal ObjectProperty CommAlgCat ULift PadicTest

open WittVector hiding map_surjective
variable {p : _} [ThePrime p] [h : CrysPeriodAlgebra]
