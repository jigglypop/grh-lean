import Lib.PadicHodge.Crystalline.PairingDefs

/-! Known result: The rank formula for the Bloch–Kato finite local condition and the size of its
annihilator. The result is stated on cocycles of a lattice in a potentially crystalline
representation, and the rank is counted from the fundamental exact sequence. Of the duality, only
the count of orders modulo p^m is proved. Source: S. Bloch, K. Kato, L-functions and Tamagawa
numbers of motives, Grothendieck Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An
introduction to the conjecture of Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm
2.1.

This file: Bloch–Kato rank formula for crystalline cocycles; positive weights and cyclotomic twists
as consequences. -/


attribute [-simp] map_eq_zero map_smul
open Function Module IsScalarTower Submodule Multiset Bcris crysCocycles Algebra IsFractionRing
  LinearMap QuotientAddGroup NeZero algebraMap PadicInt Classical Matrix
variable {p} [ThePrime p] {Γ R T T' : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T']
  [𝒥 : OverGp Γ p] {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]

attribute [local simp] funext_iff smul_sub coordAction comp_def mulVec.eq_unfold dotProduct ne
attribute [local simp ←] IsScalarTower.algebraMap_apply

attribute [local simp] Algebra.smul_def eq_sub_iff_add_eq
