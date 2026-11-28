import Lib.PadicComparison.ToricTower.CrystallineLines

/-! Known result: Crystalline comparison, which says that p-adic étale cohomology with good
reduction is crystalline. Only crystallinity is proved here, with no filtration and no
identification with crystalline cohomology. The invariants come from p-complete torsion-free rings
modulo elements with divided powers, and they are compared on toric towers one coordinate at a time.
Source: Bhatt, Morrow, Scholze, Integral p-adic Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i)
(first: Faltings, Crystalline cohomology and p-adic Galois representations, 1989); for the site,
Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12; for the line lemma, Andreatta–Brinon, Acyclicité
géométrique de B_cris relatif, 2013, Comment. Math. Helv. 88.

This file: Crystalline comparison on charts étale over tori, by adjoining roots of coordinates.
Čech–Alexander flat base change; crystalline classes span period-ring cohomology. -/

open Algebra.TensorProduct ULift TimesBNat CategoryTheory Comparison CommRingCat Envelope Fin
  IsDiscreteValuationRing LinearEquiv MvPolynomial RingHom Submodule TensorProduct
  CategoryTheory.Functor ObjectProperty Ideal.Quotient Module.Flat

variable {p : ℕ} [ThePrime p] {C C'} [Category C] [Category C'] {F F'} {c :
  @Comparison C C' _ _ F F'} {ψ : C ⥤ CommAlg OC} {ψ'} {η : ψ' ⟶ c.φ ⋙ ψ} {S : Type}

variable {R} [CommRing S] [CommRing R] {r : R →+* _ ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V :
  Subfunctor X) [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax] (i :
  pdReduction ocToAmaxModPd ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙ pdReduction r)

attribute [-instance] addCommGroupH

