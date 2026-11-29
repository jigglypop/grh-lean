import New.Selmer.ValueFamilies
import Lib.GaloisRep.BaseChange.BaseChangeLabel
import Lib.Adelic.CuspForms.BaseLevel
import New.Selmer.AptTupleDefs
import Lib.GaloisRep.Main.AvatarCompatibility
import Lib.GaloisRep.LocalGlobal.LocalTranslates
import Lib.Weil.CompactLift.RallisFormula
import Lib.GaloisRep.BaseChange.ParahoricColumns
import Lib.PadicHodge.Crystalline.GoodCriterion
import New.Lift.SparseThickLetters
import New.Lift.FewLowJumps
import New.Selmer.DeterminantBound
import Lib.PadicHodge.BlochKato.BlochKato
import Lib.CM.FormalGroup.FormalHeight
import Lib.Weil.Construction.FockThetaFunctions
import New.Selmer.TwistTheorem
import New.Selmer.RibetFirstOrder
import New.Selmer.Corepresentable
import Lib.Cyclotomic.Kolyvagin.ComponentBound

/-! Ribet's method with congruent blocks and tied auxiliary primes. In any rank the method gives a
Hecke element, polynomial in the tie parameters, that kills a determinant vanishing on lifts modulo
the ties, and on lifts it has no term below the product of all parameters, whose coefficient has
valuation bounded without the even classes. Fitting-ideal forms of Ribet's method are known for
distinct blocks in any rank and for congruent characters in rank 2. Related work:
Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method for GL2, 2023;
Bellaïche–Chenevier, Families of Galois representations and Selmer groups, 2009; Urban, Selmer
groups and the Eisenstein–Klingen ideal, 2001.

Crystalline losses above ℓ are affordable. The torsion cocycles that Ribet's method produces in the
blocks of a lift's Galois representation need not reduce from crystalline ones, but local duality
and a case analysis on ℓ bound their total distance from the crystalline condition, over all blocks
and places above ℓ, by an explicit, affordable loss. It is known that torsion crystalline classes
can miss reductions of crystalline ones by a bounded defect that vanishes for small weights. Related
work: Sweeting, Bloch–Kato conjecture for four-dimensional symplectic representations, 2025;
Chang–Diamond, Extensions of rank one (φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, 2007.

This file: Ribet's Hecke element for columns with ties; valuation at the lift within budget. -/

open Module CoeffRing ENNReal Filter Finset Fintype Function Lift Matrix NeZero NumberField
  Polynomial Matrix.Module

attribute [-instance] NormedAlgebra.toAlgebra Subalgebra.isScalarTower_left

attribute [-simp] IsUnit.dvd length_eq_zero

variable {ℓ} [ThePrime ℓ] {P} {D : Data P} {K Y n r : Type} [Fintype n] [Fintype r]
  {t ν : ℕ} {w} {τ φ : K → AbsGal D} {u : Y → GalRep ℓ D.E n} {O : CoeffRing ℓ}

variable [Fintype Y] [PadicIso ℓ] {V : AuxPair D.E r n} {c ϑ} (hc : IsApt V c ϑ)

