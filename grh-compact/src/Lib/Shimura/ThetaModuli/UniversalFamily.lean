import Lib.Shimura.IntegralModel.UniversalPoints
import Lib.Shimura.ThetaModuli.FamilyFromPoints
import Lib.Shimura.GoodReduction.HermitianAction
import Lib.Shimura.Deformation.TangentBound

/-! Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
family). Here the base is the closure of theta values at level points of PEL tori rather than being
cut out by quartic relations, the theta group is odd, and residue characteristic 2 is allowed.
Flatness comes from constant Hilbert ranks, and the group law and action come from an r-fold Riemann
theta relation. Source: D. Mumford, On the equations defining abelian varieties II, Invent. Math. 3
(1967) 75-135, section 6; theta groups in part I, Invent. Math. 1 (1966).

Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation (known
result; see Lib.Shimura.IntegralModel.ModelExistence).

This file: Analytic families immerse, finitely many meet every point; covers have only the expected
points. Universal theta family over a smooth projective base, uniformised by balls. -/
seal Finset.univ Finset.sum Finset.prod

open ThetaObject Set AlgebraicGeometry Cardinal CategoryTheory Classical Filter IsLocalRing
  NumberField ModuliPoint Submodule LocallyOfFiniteType Over TorusModel
variable {E} [Field E] [CMBase E] {D : PEL E} {R ν} [NeZero ν] {U :
  UniversalFamily D R} {J} [Finite J] {γ : J → _} (C : U.GraphClosure γ ν) {f : AnalyticFamily D}

attribute [local simp] act ratConj

open And LineBundle PeriodMap ProjSpace Ideal.IsPrime

/-- Let D be PEL data and R ⊂ E a localisation of O_E whose maximal ideals lie over primes good
for D (`PEL.IsGoodAt`). Then a universal theta family `UniversalFamily` exists: its base is
projective and smooth over R, with dense, holomorphically modelled complex objects.

Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
family). -/
axiom nonempty_universalFamily
    {E : Type} [Field E] [CMBase E] {D : PEL E} {M : Submonoid (NumberField.RingOfIntegers E)} {R : Subalgebra (NumberField.RingOfIntegers E) E} [IsLocalization M R] (hM : M ≤ nonZeroDivisors (𝓞 E)) (hR : ∀ (m : Ideal ↥R), m.IsMaximal → D.IsGoodAt (Ideal.comap (Algebra.algebraMap (NumberField.RingOfIntegers E) ↥R) m)) : Nonempty (UniversalFamily D R)
