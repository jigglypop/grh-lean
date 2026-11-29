import New.Lift.CokernelKillers

/-! Cokernel bounds and vanishing cup products for Kisin modules. Explicit powers of p
(ℓ in the Selmer bound) and of the
Eisenstein polynomial kill cokernels of Kisin modules on crystalline extensions, Galois operators
give divisibility at a known cost, and a walk along Frobenius orbits makes cup products of
crystalline classes vanish up to powers of ℓ; these tools bound the loss above ℓ in the Selmer
bound. Zero cokernel for weights of one sign, cup products via Ext, and torsion bounds by Sen
operators are known. Related work: Čoupek–Gazaki–Marmora, Exactness property of Breuil–Kisin
functors and Bloch–Kato Selmer groups, 2026; Gao–Liu, Integral Sen theory and integral Hodge
filtration, 2024; Chang–Diamond, Extensions of rank one (φ,Γ)-modules and crystalline
representations, 2011.

Part of: Length bound for crystalline classes with few low weights (see New.Lift.ExponentTheorems).

This file: Points, strictness, safe pairs and the walk along Frobenius orbits killing cup products.
Gap step: an explicit power kills cup products absent small negative weights. Long gap lemma: a deep
point from one coefficient of the E-expansion. -/

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice

namespace Lift.KummerChart.PairingSide

attribute [-simp] Equiv.Perm.coe_inv map_mul map_one smul_right_inj

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} {c : S.C} {i : Letter} (S : PairingSide O) (i : Letter) (S' : PairingSide O) (c' :
  S.C) (i' : Letter) (e : ℕ) (o₁ o' : ℕ → ℤ → ℤ)

lemma stepBack_zero (i : Letter) : i.stepBack 0 = i := rfl

/-- The inclusion of Y into the extension of C by Y, as an equivariant map of lattice data. -/
abbrev inclKer : S.Hom S.extLattice := ⟨.inl .., by aesop (add simp extensionRep)⟩

/-- The Z_p-linear map from `Lift.KummerChart.JumpLattice.kisinLoc` of the extension of C by Y to
W(C^♭) ⊗ C induced by the projection onto C. -/
noncomputable abbrev projTrivLoc :=
  S.projTriv.wittMap.restrictScalars ℤ_[p] ∘ₗ S.extLattice.kisinLoc.subtype.restrictScalars _

/-- The A_inf-submodule of elements of W(C^♭) ⊗ Ỹ, Ỹ the extension of S, with exponents o at the
letter i (`Lift.KummerChart.JumpLattice.withExponents`) that map to 0 in W(C^♭) ⊗ C. -/
noncomputable def kerWithExponents o :=
  S.extLattice.withExponents i o ⊓ (S.projTriv.wittMap.restrictScalars _).ker

/-- The type of pairings (`Lift.Pairing`) between the lattices Y and Y' of the sides S and S'. -/
abbrev SidePairing := Pairing S.toGalLattice S'.toGalLattice

/-- x lies in `Lift.KummerChart.JumpLattice.kisinLoc` of the extension, maps to p^e times the
letter-i part of 1⊗c, has exponents o, and all gx − x (g ∈ Γ') have exponents o'. -/
def pointsOver := {x ∈ S.extLattice.kisinLoc | S.projTriv.wittMap x = p ^ e • S.constantAt i' c' ∧
  x ∈ S.extLattice.withExponents i' o₁ ∧ x ∈ invariantsMod (S.extLattice.withExponents i' o')}

variable {S S' : PairingSide O} {c : S.C} {i : Letter} {c' :
  S'.C} {l κ s e e' : ℕ} {o} {o' o₁ : ℕ → ℤ → ℤ} {o₂ o₃ x w y} {P : S.SidePairing S'} {n} (hK :
  n ∈ P.thirdSide.pointsOver 1 (i.stepBack l) κ o₂ o₃ ∧ ∀ a, Antitone (o₂ a)) (hx :
  x ∈ S.pointsOver c i e o₁ o) (hw : w ∈ S.kerWithExponents i o) (hy :
  y ∈ S'.kerWithExponents i o') (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ u' ∈ S'.U (i.stepBack a), 0 <
  frobExponent l 0 o₂ a (-u - u' - 1) + o a u + o' a u') (g : galMonoid) (I : Finset ((_ : ℕ) × ℤ))

@[simp] lemma wittFst_inclKer : ∀ y, wittFst _ (S.inclKer.wittMap y) = y ∧
  S.projTriv.wittMap (S.inclKer.wittMap y) = 0 := diagTensor_induction (by simp)

variable (h : S.SidePairing S') {a κ η H W : ℕ} {b : Letter → ℕ} {ε : Letter → ℤˣ} {i : Letter} {c :
  S.C}

end Lift.KummerChart.PairingSide

namespace Lift.KummerChart.JumpLattice

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule

/-- The system of exponents obtained from o by raising the single value o(a, u) by 1. -/
@[grind] def raiseExponent (o : ℕ → ℤ → ℤ) a u b v := o b v + ite (b = a ∧ v = u) 1 0

end Lift.KummerChart.JumpLattice

namespace Lift.KummerChart

attribute [-instance] LieRinehartAlgebra.toIsScalarTower

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L : JumpLattice O} {x :
  L.Ambient} {l A : ℕ} {i : Letter} {o : ℤ → ℤ} {S : PairingSide O} (hl : 0 < l) (l : ℕ)

open algebraMap

