import Lib.ClassField.GaloisCohomology.TameCocycles

/-! Set-up for this proof: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols,
Herbrand quotient. Source: J.-P. Serre, Galois Cohomology (1997); Neukirch–Schmidt–Wingberg,
Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI; Atiyah–Wall, Cohomology of groups, in
Cassels–Fröhlich (1967), IV §8. Form here: Explicit continuous cocycles only; Shapiro's lemma only
as injectivity; corestriction is summation on functions on a coset space; Tate's lemma on the
Herbrand quotient is an index formula for a group of prime order.

Set-up for this proof: Ribet's method with congruent blocks and tied auxiliary primes. Ribet's
method in any rank, with congruent blocks and tied primes, gives a Hecke element, polynomial in the
tie parameters, that kills a determinant vanishing on lifts modulo the ties. On lifts it has no term
below the product of all parameters, whose coefficient has valuation bounded without the even
classes. Literature: Fitting-ideal forms of Ribet's method are known for distinct blocks in any rank
and congruent characters in rank 2. Related work: Dasgupta–Kakde–Silliman–Wang, The residually
indistinguishable case of Ribet's method for GL2, 2023; Bellaïche–Chenevier, Families of Galois
representations and Selmer groups, 2009; Urban, Selmer groups and the Eisenstein–Klingen ideal,
2001.

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

This file: New primes with anticyclotomic characters, auxiliary sets, families of interpolated
L-values. Anticyclotomic character of order ℓ^N ramified at one new prime with prescribed Frobenius.
Even classes, new places with tame generators, triangular system of primes. Balanced
representations, pencils of tied primes, ties, twists at a point. Selmer groups are finitely
presented: cocycles unramified off S read at finitely many points. -/

open Fintype IsDiscreteValuationRing Module Multiplicative NonarchimedeanGroup QZ QuotientGroup Set
  Subgroup Submodule Matrix.Module

variable (E) [Field E] [UnramCMField E] {E'} [Field E'] [UnramCMField E'] (S I' :
  Finset (FinPlace E')) {q ℓ : ℕ}

/-- The data at an auxiliary prime: a place A of Ω, elements γ and φ of Gal(Ω/E), and a
homomorphism h from Gal(Ω/E) to ℤ/q. -/
structure AuxPrimeData (q) where
  place : ClosurePlace
  (γ φ : Gal(Ω/E)) h : Gal(Ω/E) →* Multiplicative (ZMod q)

variable {E : Type} [Field E] [UnramCMField E]

/-- NP ≡ 1 mod q, A lies over P, φ is an arithmetic Frobenius and γ the chosen tame generator at
A, and h satisfies `IsFromU1` for T, {P}, sending γ to 1 ∈ ℤ/q. -/
structure IsAnticyclotomicAt (T P) {q : ℕ} (l : AuxPrimeData E q) extends IsFromU1 T {P} l.h where
  norm_modEq : P.q ≡ 1 [MOD q]
  isPlaceOver : IsPlaceOver l.place P
  isFrob : IsFrob l.place P.q l.φ
  notMem : P ∉ T
  tame_gen : l.γ ∈ inertiaGroup _ l.place ∧ l.h l.γ = .ofAdd 1 ∧ isPlaceOver.tameGenerator = l.γ

/-- I is auxiliary for the finite set S: every place v of I has prime norm, v and v̄ lie outside
S, and v̄ lies outside I. -/
@[grind] def IsAuxiliary := ∀ v ∈ I', v ∉ S ∧ v.q.Prime ∧ star v ∉ I' ∧ star v ∉ S

/-- A family: continuous characters ν_i and values val(I, χ), a fixed integral combination of
values of χ for auxiliary I, with val(∅, 1) ≠ 0; for χ anticyclotomic of modulus I, adding P
raises the valuation by ≤ 8c if all v(1 − ν_iχ^{±1}(Frob_P)) ≤ c. -/
structure IsFamily (S : Finset (FinPlace E)) {ℓ : ℕ} {T} [ThePrime ℓ] (ν :
  T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (val : _ → (Gal(Ω/E) →* PadicAlgCl ℓ) → _) where
  continuous_unitary i : Continuous (ν i)
  exists_interp I : IsAuxiliary S I → ∃ (α : Type) (_ : Fintype α) (g c : α → _),
    (∀ a, ‖c a‖ ≤ 1) ∧ ∀ χ, val I χ = ∑ a, c a * χ (g a)
  val_insert_le I : ∀ P ∉ I, IsAuxiliary S (insert P I) → ∀ χ, IsFromU1 (placesDividing E ℓ) I χ →
    ∀ (A : ClosurePlace) φ, IsPlaceOver A P → IsFrob A P.q φ → ∀ c : NNReal, (∀ i (t : ℤˣ),
    ellVal (1 - (ν i φ).1 * χ φ ^ t.1) ≤ c) → ellVal (val (insert P I) χ) ≤ ellVal (val I χ) + 8 * c
  val_empty_ne_zero : val ∅ 1 ≠ 0

variable {E₁ : Type} [Field E₁] [UnramCMField E₁] {ℓ' : ℕ} [ThePrime ℓ] {E Λ J : Type} [Field E]
  [UnramCMField E] [CommRing Λ] {e'} (ν) (w' : J → FinPlace E) (τ φ :
  J → Gal(Ω/E)) (a' : Gal(Ω/E)) (S Q : Finset (FinPlace E))

/-- The even classes: locally constant cocycles c in (O/ℓ^ν)(−e), unramified off ℓ, S and S̄,
with c(g^c) = c(g), vanishing on the elements of decomposition groups above ℓ in ker cyc. -/
def evenClasses (O : CoeffRing ℓ) S ν e := {c ∈ selmerModule (tateTwist ℓ E O e)
  (placesDividing E ℓ ∪ .conjClosure S) ∅ (QuotSpan (ℓ ^ ν : ↑O)) |
  (∀ g, c (conjGal g) = c g) ∧ ∀ g ∈ shaLocalSet ℓ E 1, c g = 0}

/-- Each w_j is a place not above ℓ, φ_j fixes the ℓ^ν-th roots of unity, and τ_j is the chosen
tame generator at some place over w_j. -/
def IsNewPlaces (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) := ∀ j, w j ∉ placesDividing E ℓ ∧
  cycCharMod Ω (ℓ ^ ν) (φ j) = 1 ∧ ∃ A, ∃ h : IsPlaceOver A (w j), h.tameGenerator = τ j

/-- Ordered places w_j, serving twists 0 < ty_j < t, cut down the even classes modulo ℓ^ν one
after another up to ℓ^h; a separates the characters cyc^{−e} up to ℓ^h; c bounds the total
cost. -/
structure IsPrimeTriangle (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) (a : Gal(Ω/E)) [LinearOrder J]
  [Fintype J] (t) (ty : J →o {e : Fin t // 0 < e.1}) (h c) where
  isNewPlaces : IsNewPlaces ν w τ φ
  detect : ∃ s : Finset _, (card J + s.card) * h ≤ c ∧ ∀ (O : CoeffRing ℓ) e, ∀ z ∈ selmerModule
    (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)), (∀ g ∈ s, z g = 0) → z = 0
  prod_dvd (e : Fin t) : ∏ k ∈ {e}ᶜ, ((cycChar Ω ℓ a⁻¹ ^ e.1).1 - (cycChar Ω ℓ a⁻¹ ^ k.1).1) ∣ ℓ ^ h
  step O j : ∀ z ∈ evenClasses O (.range w) ν (ty j).1, (∀ i < j,
    z (τ i) = 0 ∧ ((ty i).1 = (ty j).1 → z (φ i) = 0)) → ℓ ^ h • z (τ j) = 0
  coboundary (O : CoeffRing ℓ) e : let d g := cycInv ℓ E O g ^ e.1.1 - 1
    2 ^ 2 * d a ^ 2 ∣ (ℓ ^ h : ↑O) ∧ ∀ z ∈ evenClasses O ∅ ν e.1, (∀ j, ty j = e → z (φ j) = 0) →
               ∀ g, d a • (z + z) g = d g • (z + z) a

/-- Q is auxiliary for S and prime to ℓ, ψ is anticyclotomic of modulus Q, and ∑_{P∈Q} v(ψ(σ_P)
− 1) ≤ c, σ_P the tame generator at some place over P. -/
def IsAuxTwist (ψ : Gal(Ω/E) →* PadicAlgCl ℓ) c := IsAuxiliary S Q ∧ IsFromU1 (placesDividing E ℓ) Q
  ψ ∧ ∃ σ, IsNewPlaces 0 ((↑) : Q → _) σ 1 ∧ ∑ k, ellVal (ψ (σ k) - 1) ≤ c

variable {e} {ν : ℕ} {w₁ : J → FinPlace E} {τ φ : J → Gal(Ω/E)} (hw :
  IsNewPlaces ν w₁ τ φ) {n : Type} [Fintype n]

variable (ℓ : ℕ) [ThePrime ℓ] {E ι G O O' n σ : Type} [Field E] [UnramCMField E] [CommRing O]
  [CommRing O'] [Fintype n] [Fintype σ] [Monoid G] {q : ℕ} [NeZero q] (h : σ → G →* Multiplicative
  (ZMod q)) (y : σ → O) (hy : ∀ j, y j ^ q = 1) (S S₀ J : Finset (FinPlace E)) (l M : ℕ)

/-- For finite sets S, J of places of E, the union of S, J and the complex conjugate of J. -/
@[grind] noncomputable def unionWithConj := S ∪ (J ∪ J.image star)

/-- The character g ↦ ∏_j y_j^{h_j(g)} of G with values in O, for homomorphisms h_j to ℤ/q and
q-th roots of unity y_j. -/
@[simps] def pointChar : G →* O := ⟨⟨fun g ↦ ∏ j, y j ^ (h j g).toAdd.val, by simp⟩, by
  simp [ZMod.val_add, ← pow_eq_pow_mod, *, pow_add]⟩

/-- For e: O' → O, ρ over O' and y in O^σ, the matrix function g ↦ ∏_j y_j^{h_j(g)}·e(ρ(g)) over
O, exponents taken in [0, q). -/
def twistAtPoint (e : O' →+* O) (ρ : G → Matrix n n _) g :=
  (∏ j, y j ^ (h j g).toAdd.val) • (ρ g).map e

/-- The reduction modulo l^M of a matrix representation ρ over O. -/
noncomputable def reduceModPow (ρ : G →* Matrix n n O) :=
  (algebraMap O (QuotSpan (l ^ M : O))).mapMatrix.1.comp ρ

/-- ρ is balanced up to β: continuous modulo ℓ^M, unramified off S, spanning all matrices, more
than 4n + 2 residues, coboundaries obeying L; γ, inertial at S off ℓ, and γ^{−c} act by one
scalar s with s ± 1 units; some g, g^{−c} act by scalars α, α', and for a ∣ ℓ^M, Σ_{v∈S}
(least length of `localCocycles`) + n·v(α − cyc(g^c)α') ≤ (|S| + f)·length (O/a)^n + β,
f the number of infinite places of E. -/
structure IsBalanced [PadicIntegerRing O ℓ] (ρ : Gal(Ω/E) →* Matrix n n O) (L γ β M) where
  isLocallyConstant : IsLocallyConstant (reduceModPow ℓ M ρ)
  unramified : ∀ g ∈ inertiaAbove Sᶜ, ρ g = 1
  span_eq_top : span O (.range ρ) = ⊤
  scalar_inertia : γ ∈ inertiaAbove (S \ placesDividing E ℓ) ∧
    ∃ s : O, (ρ (conjGal γ)⁻¹ = s • 1 ∧ ρ γ = s • 1) ∧ IsUnit (s + 1) ∧ IsUnit (s - 1)
  lt_card_residue : 4 * card n + 2 < .card (IsLocalRing.ResidueField O)
  coboundary_mem (a : O) (b : n → QuotSpan a) : (ρ · • b - b) ∈ obeying (O := O) L _
  local_length_le : ∃ g α α', (ρ g = α • 1 ∧ ρ (conjGal g)⁻¹ = α' • 1) ∧ ∀ a : O, a ∣ ℓ ^ M →
    ∑ v ∈ S, (⨅ A : {A // IsPlaceOver A v},
    length O (localCocycles ρ L A.1 (QuotSpan a))) + card n * addVal O (α - cycCharIn O Ω
    ℓ (conjGal g) * α') ≤ (S.card + numInfPlaces E) • length O (n → QuotSpan a) + β

/-- An auxiliary set J with anticyclotomic characters h_w modulo ℓ^N, Frobenii φ_v and slopes,
and P₀ ∈ J with φ_{P₀} ∈ W; for v ≠ P₀, h_w(φ_v) is 1 if w = P₀, else 0; U_i holds at φ_v,
φ_v^{−c} where slope i is nonzero. -/
structure IsPencil (U : ι → _ → Prop) (W : Set _) (N P₀ J) (x : _ →
  AuxPrimeData E (ℓ ^ N) × (ι → O)) where
  auxiliary : IsAuxiliary S₀ J
  helper_mem : P₀ ∈ J
  anticyclotomic : ∀ v ∈ J, IsAnticyclotomicAt (placesDividing E ℓ) v (x v).1
  char_frob : ∀ v ∈ J, v ≠ P₀ → ∀ w ∈ J, (x w).1.h (x v).1.φ = ite (w = P₀) (.ofAdd 1) 1
  helper_near : (x P₀).1.φ ∈ W
  frob_trivial : ∀ v ∈ J, ∀ i, (x v).2 i ≠ 0 → ∀ b, U i (idOrConjInv b (x v).1.φ)


