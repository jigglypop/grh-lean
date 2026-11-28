import Lib.Adelic.Witt.FrameAction

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Relative lengths, kernels and determinants over a DVR; functions cut by matrix relations.
Elementary bounds for relative lengths of Z_p-submodules: additivity, torsion layers, generators.
Fitting ideals: base change, one more relation, iterated along a triangular family. Duality over
O/p; dividing by a finite-length submodule costs its length in Fitting ideals. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

section

attribute [-simp] map_eq_zero

open Matrix Module Submodule LinearMap Classical Finsupp LinearEquiv IsDiscreteValuationRing Ideal
variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [Ring A] {m M M' : Type*}
  [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] (S T : Submodule A M)
  (R : Set (Γ →₀ Matrix n n O)) (B : Type*) [AddCommGroup B] [Module O B] {B' : Type*}
  [AddCommGroup B'] [Module O B'] {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O')
  (Z : Submodule O (Γ → n → O)) {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-- O is a discrete valuation ring (in particular a domain). -/
class DVR O [CommRing O] extends IsDomain O, IsDiscreteValuationRing O

/-- The quotient ring O/aO. -/
abbrev QuotSpan (a : O) := O ⧸ span {a}

/-- O is a discrete valuation ring of characteristic 0, finite and free over ℤ_ℓ, with finite
quotients by nonzero ideals: the integer ring of a finite extension of ℚ_ℓ. -/
class PadicIntegerRing O (ℓ : outParam ℕ) [Fact ℓ.Prime] [CommRing O] extends Algebra ℤ_[ℓ] O,
  DVR O, CharZero O, Free ℤ_[ℓ] O, Module.Finite ℤ_[ℓ] O, Ring.HasFiniteQuotients O

instance [h : Ring.HasFiniteQuotients O] [NeZero a] : Finite (QuotSpan a) := h.1 (by aesop)

/-- For a finitely supported f from Γ to n × n matrices over O, the O-linear map c ↦ Σ_γ
f(γ)c(γ) from functions Γ → B^n to B^n. -/
@[simp] def relEval := bilinearCombination (Matrix n n O) O (α := Γ) (M := n → B).flip

/-- The submodule of functions c: Γ → B^n obeying every relation f in R, that is Σ_γ f(γ)c(γ) = 0 in
B^n. -/
def obeying := ⨅ f ∈ R, (relEval B f).ker

/-- The matrix-valued finitely supported function obtained from f by applying the ring
homomorphism e: O → O' to every matrix entry. -/
def mapRel (f : Γ →₀ Matrix n n O) := f.mapRange e.mapMatrix (by simp)

/-- The length of S/(S ∩ T) as an A-module, for submodules S, T of M. -/
def relLength := length A (S ⧸ T.submoduleOf S)

lemma relLength_ker : relLength S f.ker = length A (S.map f) :=
  f.range_domRestrict S ▸ (f.domRestrict S).quotKerEquivRange.length_eq

@[simp] lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker,
  S.map_id]

variable {R B S T Z}

lemma smul_quot_eq_zero_of_dvd : a ∣ p → ∀ b : QuotSpan a,
  p • b = 0 := by simp_all [dvd_def, Algebra.smul_def]

lemma nsmul_quot_eq_zero {ℓ M : ℕ} (h : a ∣ ℓ ^ M := by rfl) : ∀ x : QuotSpan a, ℓ ^ M • x = 0 :=
  mod_cast smul_quot_eq_zero_of_dvd h

lemma mem_obeying : c ∈ obeying R B ↔ ∀ f ∈ R, relEval B f c = 0 := by simp [obeying]

/-- The set of matrix-valued relations, one for each pair (g, h), expressing the cocycle
identity c(gh) = c(g) + ρ(g)c(h). -/
def cocycleRels [Mul Γ] (ρ : Γ → Matrix n n O) :=
  {f | ∃ g h, f = .single (g * h) 1 - .single g 1 - Finsupp.single h (ρ g)}

lemma mem_obeying_cocycleRels [Mul Γ] {ρ : Γ → Matrix n n O} : c ∈ obeying (cocycleRels ρ) B ↔ ∀ g
  h, c (g * h) = c g + ρ g • c h := by aesop (add simp [obeying, cocycleRels, sub_eq_iff_eq_add'])

@[simp] lemma relLength_eq_zero : relLength S T = 0 ↔ S ≤ T := by simp [relLength, length_quotient]

variable [DVR O]

@[simp] lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a :=
  Ring.ord_eq_addVal a

end

open Module Submodule Cardinal Function Matrix IsDiscreteValuationRing

namespace Lift

variable {p V} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V] {L L' L'' : Submodule ℤ_[p] V}
  {m n : ℕ}

end Lift

variable {R ι : Type} [CommRing R] [Fintype ι] {N : Submodule R (ι → R)}

variable {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
  (Φ : (n → O) →ₗ[O] ι → R) (z : G → _) (N : Submodule R (ι → R)) (p : O)

variable {Φ N p} [Fintype n] (hp : p ≠ 0) (hN : ∀ v, Φ (p • v) ∈ N)
include hp hN
