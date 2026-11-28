import Lib.General.LinearAlgebra.CommonEigenvectors

/-! Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a
lattice (known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).

This file: Wedderburn tools, Brauer-Nesbitt, Clifford, representation from a trace, continuity from
the trace. -/

open Algebra ConjAct Fintype IsArtinianRing LinearMap Matrix Pi Submodule Units

attribute [local simp ←] single_mul_left

attribute [local simp] sum_sigma Matrix.mul_assoc Matrix.mul_sum Matrix.sum_mul

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [Fintype N] {m} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

/-- The product ∏_i M_{d_i}(k) of the matrix rings of sizes d_i over k, for a finite family of
natural numbers d_i. -/
abbrev PiMat k (d : Fin m → ℕ) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) k

/-- The element of the product of matrix algebras M_{d_i}(k) that is the matrix unit E_ab in
factor i and zero elsewhere; a, b default to 0. -/
noncomputable abbrev piMatrixUnit i (a b : Fin (d i) := 0) : PiMat k d := single i (single a b 1)

variable {p : Matrix n n k} (f : PiMat k d →ₐ[k] Matrix N N k) (f' : PiMat k d →ₐ[k] Matrix n n k)
  [CharZero k] [IsAlgClosed k] [Ring B] [Group H] [Algebra k B] [Module.Finite k B] (ρ : G →* B)

lemma trace_of_idempotent (e : IsIdempotentElem p) : p.trace = p.rank ∧ (p = 0 ↔ p.trace = 0) := by
  simp [p.trace_toLin'_eq ▸ (e.map toLinAlgEquiv').isProj_range.trace, range_eq_bot]; rfl

attribute [local ext] ext_linearMap

omit [∀ i, NeZero (d i)] in
lemma IsTraceNondeg.of_span_piMat {s} (u : span k (.range s) = ⊤) (e : ∀ g, f' (s g) = r g) :
    IsTraceNondeg r := fun x hx h ↦ (mem_span.1 hx f'.range.toSubmodule (by aesop)).rec fun a E ↦ by
  choose c he b hb using by simpa [le_antisymm_iff, mem_span_singleton] using
    IsSemisimpleRing.ideal_eq_span_idempotent (_ ∙ a)
  rw [← E, ← hb, map_mul, (trace_of_idempotent (he.map _)).2.2, mul_zero]
  refine closure_induction ?_ ?_ ?_ (u.ge ⟨⟩ : c ∈ _) <;> simp_all [x.trace_mul_comm, add_mul]

section

omit [CharZero k] [IsAlgClosed k]

end

variable (k) in
/-- The span of ρ(G) in B is semiprime: any x in it with x ρ(g) x = 0 for all g is zero. -/
def HasSemiprimeSpan := ∀ x ∈ span k (.range ρ), (∀ g, x * ρ g * x = 0) → x = 0

/-- Wedderburn–Clifford: k algebraically closed of characteristic 0, B finite-dimensional, f(H)
normal, no nonzero x in span ρ(G) with xρ(G)x = 0. Then ρ∘f = F∘s with s(H) spanning a
finite product of matrix algebras and F an injective algebra map into B. -/
lemma exists_wedderburn (f : H →* G) (h : HasSemiprimeSpan k ρ) (hf :
  f.range.Normal := by exact ⟨by simp⟩) : ∃ b d,
  ∃ (_ : ∀ i : Fin b, NeZero (d i)) (s : H →* PiMat k d) (F : _ →ₐ[k] B), (∀ i, F (piMatrixUnit i) ≠
  0) ∧ span k (Set.range s) = ⊤ ∧ ∀ g, F (s g) = ρ (f g) := let A := adjoin k (Set.range (ρ.comp f))
  have u := MonoidHom.mclosure_range (ρ.comp f) ▸ adjoin_eq_span k _
  have := of_finite k A
  have c g : A ≤ A.comap (MulSemiringAction.toAlgHom k B (toConjAct (ρ.toHomUnits g))) :=
    adjoin_le fun _ ⟨y, _⟩ ↦ subset_adjoin ((hf.1 _ ⟨y, rfl⟩ g).imp (by aesop))
  have ⟨_, d, h, ⟨e⟩⟩ := (isSemisimpleRing_iff_jacobson.2
    ((eq_bot_or_exists_atom_le _).resolve_right fun ⟨_, a, l⟩ ↦ a.bot_lt.2 fun (x : A) m ↦
    x.ext (h _ (span_mono (by simp) (u.le x.2)) fun g ↦ by
    simpa [units_smul_def, mul_assoc, Subtype.ext_iff] using (a.2 _ (FG.of_finite.jacobson_smul_lt
      a.1)).le (smul_mem_smul (@Ring.le_comap_jacobson _ _ _ _ (.restrict _ _ _ (c g⁻¹)) ⟨(⟨⟨_, c g
      ·.2⟩, by aesop⟩)⟩ _ (l m)) m)))).exists_algEquiv_pi_matrix_of_isAlgClosed k
  have e : A ≃ₐ[k] PiMat k d := by convert! e
  ⟨_, _, h, .comp e ((ρ.comp f).codRestrict A (by bound)), A.val.comp e.symm, by
  erw [Set.range_comp e, span_image e.toLinearMap, (span_range_subtype_eq_top_iff ..).2 u.symm]
  simp [← ext_iff, Matrix.single]⟩

omit [CharZero k] [IsAlgClosed k] in
/-- Let r: G → GL_n(k) have non-degenerate trace form on the span of r(G). Then any x in that span
with x r(g) x = 0 for all g is zero. -/
lemma IsTraceNondeg.hasSemiprimeSpan (h : IsTraceNondeg r) :
  HasSemiprimeSpan k ((coeHom _).comp r) := (h · · ∘ fun H g ↦
  (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by erw [sq, ← mul_assoc, H, zero_mul]⟩).eq_zero)

/-- Clifford's theorem: over an algebraically closed field of characteristic zero, if r: G →
GL_n(k) is semisimple (trace form non-degenerate on its span) and f: H → G has normal image,
then r ∘ f is semisimple in the same sense. -/
lemma IsTraceNondeg.comp (h : IsTraceNondeg r) (f : H →* G) (hf :
  f.range.Normal := by simp <;> infer_instance) :
  IsTraceNondeg (r.comp f) := let ⟨_, _, _, _, F, h⟩ := exists_wedderburn _ f h.hasSemiprimeSpan hf
  h.2.elim (of_span_piMat F)
