import Lib.GaloisRep.Pseudocharacter.SemisimpleReps

/-! Known result: pseudocharacters, Brauer–Nesbitt, Clifford, and the fact that compact subgroups of
GL_n stabilise a lattice. The hypothesis of `exists_rep_of_pseudo` asks for all polynomial
identities among traces, not only the Frobenius
identity, so no invariant theory is needed. Semisimple means a non-degenerate trace form on the span
of the image, in characteristic 0, and limits of traces and continuity from the trace are added.
Source: R. Taylor, Galois representations associated to Siegel modular forms of low weight, Duke
Math. J. 63 (1991), Theorem 1; R. Rouquier, Caractérisation des caractères et pseudo-caractères, J.
Algebra 180 (1996); K. Conrad, Compact subgroups of GL_n(Qbar_p) (note).

This file: Cancelling disjoint sets of characters from two semisimple representations with equal
trace differences. Traces of powers determine eigenvalues and characteristic polynomials in
characteristic zero. Functions obeying all trace identities are traces of semisimple
representations. det(1 - cN) as product over eigenvalues. A vanishing finite sum descends along a
map, weighted by fibre sizes. -/

section

variable {k G m : Type} [Field k] [Group G] [Fintype m] (μ : G →* kˣ) (R : G →* GL m k)

/-- For a character μ of G and a matrix representation R over k, the representation g ↦
μ(g)R(g). -/
noncomputable abbrev twistByChar := MonoidHom.mk' (fun g ↦ μ g • R g) (by aesop (add simp
        smul_mul_smul))

open Matrix Polynomial IsAlgClosed
variable {k : _} {n} [Field k] [IsAlgClosed k] [Fintype n] (A : Matrix n n k)

/-- For a square matrix A over an algebraically closed field and a polynomial q, det q(−A) is
the product of q(−x) over the roots x of the characteristic polynomial of A, counted with
multiplicity. -/
lemma det_aeval_neg_eq_prod_roots q : (aeval (-A) q).det = (A.charpoly.roots.map (q.eval <|
  -·)).prod := by refine Submonoid.closure_induction_left ?_ ?_ (splits q) <;> simp_all [or_imp,
  forall_and, ← (splits _).eval_eq_prod_roots_of_monic, charpoly_monic, card_roots_eq_natDegree,
  neg_add_eq_sub, eval_charpoly, algebraMap]

end

open Filter MvPolynomial Finset Submodule Metric Matrix MonoidAlgebra Ideal.Quotient LinearMap
  Module IsAlgClosed IsUniformAddGroup
variable {k K G n ι : Type} [Field k] [NormedField K] [Group G] [Fintype n] (S : Set (ι → K))

variable {S f}

attribute [local simp] Multiset.esymm det_apply DFunLike.ext_iff Finsupp.sum lift_apply
  Function.comp_def mul_assoc Prod.fst_prod Prod.snd_prod eval_monomial mul_sum Finsupp.prod

lemma det_one_sub_smul_eq_prod_roots {n} [Fintype n] (N : Matrix n n ℂ) c : (1 - c • N).det =
    (N.charpoly.roots.map (1 - c * ·)).prod := by simpa using! det_aeval_neg_eq_prod_roots N (1 +
  c • .X)

lemma finsum_image_eq_zero_of_fibers {T C S} (hS : S.Finite) ψ {G : T → ℂ} {F :
  C → ℂ} {D} (h₀ : ∑ᶠ t ∈ S, G t =
  0) (hN : ∀ t ∈ S, F (ψ t) / Nat.card {s ∈ S | ψ s = ψ t} = G t / D) : ∑ᶠ c ∈ ψ '' S, F c = 0 := by
  lift S to Finset T using hS; rw_mod_cast [finsum_mem_finset_eq_sum] at *
  rw [S.sum_image', ← S.sum_div, h₀, zero_div D]
  intros; rw [Finset.sum_eq_card_nsmul, nsmul_eq_mul, mul_div_cancel₀] <;> simp_all [← hN]; tauto
