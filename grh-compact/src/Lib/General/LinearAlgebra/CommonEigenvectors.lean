import Lib.General.LinearAlgebra.SubmersionZero

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

This file: Auerbach's lemma: basis dual to chosen forms with all forms bounded by one. Steinitz:
embeddings of a countable ring extend to field isomorphism with C. Embeddings of countable rings
into C extend to fields of continuum size. Semisimplicity by trace form, free integers, minors
criterion for linear dependence. Common eigenvectors and eigencharacters of commuting operators;
sorting by adjacent swaps. -/

open Module Cardinal Finsupp IsAlgClosed LieModule LieSubalgebra LinearMap Matrix Submodule
  Module.Basis

/-- Let f : K → ℂ and g : K → L be injective ring maps from a nonzero countable commutative
ring, L an algebraically closed field of the cardinality of ℂ. Then g = σ ∘ f for some
isomorphism σ : ℂ → L. -/
lemma exists_ringEquiv_extend {L K} [Field L] [IsAlgClosed L] [CommRing K] [Countable K]
    (e : #ℂ = #L) (f : K →+* ℂ) (g : K →+* L) (hf : (⇑f).Injective := by apply RingHom.injective)
    (hg : (⇑g).Injective := by apply RingHom.injective) : ∃ σ : ℂ ≃+* L, ∀ a, σ (f a) = g a := by
  algebraize [f, g]
  erw [← faithfulSMul_iff_algebraMap_injective] at *
  choose _ E using @exists_isTranscendenceBasis K
  have := f.domain_nontrivial
  use equivOfTranscendenceBasis _ _ (lift_mk_eq'.1 (by simp_all [← e, aleph0_lt_continuum,
    ↓← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt (R := K) Subtype.val])).some (E ℂ)
    (E L), fun a ↦ by erw [@IsAlgClosure.equivOfEquiv_algebraMap (s := algebraMap _ _ a)]; aesop

variable {k G n : Type} [Field k] [Group G] [Fintype n] (r : G →* GL n k)

/-- Non-degeneracy of the trace form on the span of r(G): any x in that span with tr(x r(g)) = 0
for all g is zero. -/
def IsTraceNondeg := ∀ x ∈ span k (.range (r · |>.1)), (∀ g, (x * r g).trace = 0) → x = 0

/-- Homogenisation by a linear form F: for a polynomial P over R of total degree at most N there
is a homogeneous G of degree N with φ(G) = φ(P) for every R-algebra map φ with φ(F) = 1. -/
lemma exists_homogenization {ι R N} [CommRing R] {F} (c : @MvPolynomial.IsHomogeneous ι R _ F 1) P
    (h : P.totalDegree ≤ N) : ∃ G, MvPolynomial.IsHomogeneous G N ∧ ∀ {A : Type} [CommRing A]
    [Algebra R A] (φ : _ →ₐ[R] A), φ F = 1 → φ G = φ P :=
    ⟨_, .symm ⟨fun v e ↦ by simpa [e] using congr(v $P.sum_homogeneousComponent), .sum _ _ _ fun n
    _ ↦ .subst (by grind) ((c.pow (N - n)).mul (P.homogeneousComponent_mem n))⟩⟩

variable {k : Type*} {W ι} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W] (φ : ι → End k W)
  {S : Submodule k W} [Module.Finite k S]
