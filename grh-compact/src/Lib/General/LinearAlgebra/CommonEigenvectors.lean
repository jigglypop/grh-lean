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

/-- The integers e_i are free: vectors α, β of natural numbers with Σα_i = Σβ_i ≤ (n+1)² and
Σα_i e_i = Σβ_i e_i are equal. -/
def FreeInts {n} (e : Fin n → ℤ) := ∀ d ≤ (n + 1) ^ 2, {α | degree α = d}.InjOn (weight e)

/-- For functions v_i: X → k to a field k, indexed by a finite set n, the determinants
det(v_j(x_i)) vanish for all families (x_i) of points of X indexed by n if and only if the
v_i are linearly dependent over k. -/
lemma minors_eq_zero_iff {X} {v : n → X → k} :
    (∀ x, Matrix.det (of (_root_.flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v :=
    ⟨fun h H ↦ det_one.trans_ne one_ne_zero congr($(detRowAlternating.ext_of_span_eq_top
    (fun _ ↦ span_flip_eq_top_iff_linearIndependent.2 H) (φ' := 0) h) _), fun h x ↦
    det_eq_zero_of_not_linearIndependent_cols (h ∘ .of_comp (.funLeft k k x))⟩

variable {k : Type*} {W ι} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W] (φ : ι → End k W)
  {S : Submodule k W} [Module.Finite k S]

/-- For commuting endomorphisms φ_m of a finite-dimensional space over an algebraically closed
field and a proper subspace U, there are scalars χ_m whose joint generalised eigenspace is
not contained in U and which are the eigenvalues of a common nonzero eigenvector. -/
lemma exists_eigenvector_of_commute (hS : ∀ m, ∀ x ∈ S, φ m x ∈ S)
    (c : ∀ m n, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {U} (hU : U ≠ ⊤) : ∃ χ : ι → k, ¬⨅ m,
    End.maxGenEigenspace (restrict _ (hS m)) (χ m) ≤ U ∧ ∃ x ∈ S, x ≠ 0 ∧ ∀ m, φ m x = χ m • x := by
  let := @LieRing.ofAssociativeRing; let L := lieSpan k _ (.range (restrict _ <| hS ·))
  have : IsLieAbelian L := by aesop
  cases' by simpa [*, genWeightSpace] using congr($(iSup_genWeightSpace_eq_top' k L S) ≤ U) with χ H
  exact ⟨_, H ∘ .trans (iInf_mono' (⟨⟨_, subset_lieSpan ⟨·, rfl⟩⟩, le_rfl⟩)),
    (exists_forall_lie_eq_smul _ _ _ χ).imp' (↑) fun _ ⟨h, e⟩ ↦ by simp [← S.coe_smul, ← e, h]⟩

/-- A representation of a commutative monoid on a non-zero finite-dimensional space over an
algebraically closed field has a common eigenvector, and its eigenvalues form a character. -/
lemma exists_eigencharacter {M} [CommMonoid M] (ρ : M →* End k W) (hS : ∀ m, ∀ x ∈ S, ρ m x ∈ S)
    (h : ¬S ≤ ⊥) : ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m, ρ m x = χ m • x := by
  have ⟨χ, _, x, _, h, e⟩ := exists_eigenvector_of_commute ρ hS
    (by simp [← End.mul_apply, ← map_mul, mul_comm]) (h ∘ comap_subtype_eq_top.1)
  use ⟨⟨χ, ?_⟩, ?_⟩, x <;> simp [← smul_left_inj h, ← e 1, ← e (_ * _), smul_smul, mul_comm, *]
