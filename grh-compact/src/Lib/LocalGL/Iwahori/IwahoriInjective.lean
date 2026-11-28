import Lib.LocalGL.Iwahori.IwahoriConjugation
import Lib.GaloisRep.Main.HeckeOperatorOfFunction

/-! Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Conjugation of parahorics by monomial matrices; quadratic relation of the Iwahori Hecke
algebra. Some strictly dominant U-operator is injective; values of exponents on monomial
translates. -/

open Finset Equiv Fint Function IsLocalRing Matrix OrderDual Units Valued WithZero

attribute [local simp] Pi.mulSingle_apply transvectionGL_mem_proIwahori

variable {F W} [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] [AddCommGroup W] [Module ℂ W] {N} {ρ :
  Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {x c d} {g : GL (Fin N) F} {a b : Fin N} {φ : ρ →ₗ[ℂ] W}
  (h : a ⋖ b) {h' : a ≠ b} {ϖ : Fˣ} (hϖ : v ϖ.1 = exp (-1)) {y z ξ l t K} (hl : IsExponent ρ ξ l)

omit [CompactSpace 𝒪[F]] in
@[grind] lemma mem_blockParahoric {c : ℕ → ℕ} : g ∈ blockParahoric c ↔ g ∈ intGL _ 𝒪[F] ∧
  ∀ i j, c j.1 < c i.1 → v (g i j) < 1 := .rfl

omit [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] in
@[local simp] lemma swap_mul_transvectionGL (h : a ≠ b) (u : Fˣ) : permGL (swap a b) *
  transvectionGL h u.1 = transvectionGL h u.1⁻¹ * diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b
  u) * transvectionGL h.symm u.1⁻¹ := by ext; simp [PEquiv.toMatrix_mul_apply, transvection,
  mul_add, add_mul, single_apply, diagonal_apply, @apply_ite Fˣ]; grind
