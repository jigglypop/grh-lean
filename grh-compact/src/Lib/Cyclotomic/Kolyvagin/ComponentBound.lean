import Lib.PadicHodge.Crystalline.RegularityFrobenius
import Lib.ClassField.GaloisCohomology.TameCocycles

/-! Known result: Stickelberger annihilation and the Kolyvagin–Rubin bound for odd twisted
components. Here the value is taken at a negative integer in place of zero. For an integer X
divisible by the Stickelberger elements, 4X² kills the odd component at every prime, and for large
primes ℓ at most v_ℓ(X)+1 Galois elements detect its classes. Source: J. Coates, W. Sinnott, An
analogue of Stickelberger's theorem for the higher K-groups, Invent. Math. 24 (1974) 149-162; K.
Rubin, Euler Systems, 2000, III.4, Thm 4.6.

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. Here they carry a
Tate twist and a Dirichlet character, and they are cocycles over the rationals that vanish at one
fixed element. The file treats ramification, the Frobenius-to-inertia relation and the link of the
bottom class with the Stickelberger element. Source: K. Rubin, Kolyvagin's system of Gauss sums,
Arithmetic Algebraic Geometry (Texel 1989), Progr. Math. 89, 1991, 309-324; with a Tate twist, G.
Banaszak, W. Gajda, Euler systems for higher K-theory of number fields, J. Number Theory 58 (1996).

This file: Kolyvagin derivative cocycles of Gauss sums: ramification and the Frobenius-to-inertia
relation. Artin reciprocity and Kummer duality relations for twisted cocycles over cyclotomic
fields. Stickelberger annihilation of odd twisted classes; Kolyvagin-Rubin bound on detecting
elements. -/

open Classical Finset Function HasEnoughRootsOfUnity MonoidHom MulAut Multiplicative NeZero
  Pointwise QZ Representation Submodule DiscreteUnits ZMod Ideal.Quotient

variable {O : Type} [CommRing O] {B : ClosurePlace} {g : Gal(Ω/ℚ)} {u} {m a M N l n e : ℕ} [NeZero
  m] [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O] {ψ : DirichletCharacter O N}

attribute [-simp] _root_.map_smul

variable {O M : Type} [CommRing O] {N l m e q ν : ℕ} [NeZero N] [NeZero m] [Fact l.Prime]
  [Fact q.Prime] [PadicIntegerRing O l] {ψ : DirichletCharacter O N} {g τ φ : Gal(Ω/ℚ)} {B :
  ClosurePlace} [AddCommGroup M] [Module O M] {χ : _ →* Oˣ} {s z} (hz :
  z ∈ vanishingCocycles χ M s) {a : ℕ} (ha : l.Coprime a)
  (h1 : a ≡ 1 [MOD N]) (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x} (hx : x ∈ component l e ψ ν)

attribute [local simp↓] nsmul_quot_eq_zero

variable {O : Type} [CommRing O] {N l e X ν : ℕ} [NeZero N] [L :
  Fact l.Prime] [PadicIntegerRing O l] {ψ : DirichletCharacter O N} (h :
  IsStickelbergerBound N e X) (hc : cycPowDirichlet l e ψ cmConj = -1) (he : e ≠ 0) (n : ℕ) {a : ℕ}

include h hc he

open _root_.Nat
