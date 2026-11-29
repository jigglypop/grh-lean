import Lib.Adelic.Adeles.AdditiveCharDefs
import Lib.Shimura.Uniformisation.LieExponential
import Lib.General.Analysis.FundamentalDomain

/-! Known result: Frobenius' dimension formula and irreducibility of the theta group. The form here
is basis-free and says that the square of the dimension is the index of the lattice in its dual. It
is proved together with irreducibility from a theta kernel on the torus, with no symplectic basis,
and the orthogonality relation and absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

This file: Theta series converge; Frobenius dimension formula, irreducibility and Schur's lemma for
the theta group. -/


open FourierTransform Complex Module MeasureTheory QuotientAddGroup Fintype Quotient
  LinearMap.BilinForm Submodule Finset ComplexConjugate IsZLattice
variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L] {B :
  LatticeForm L} {χ f} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)
attribute [local simp] funext_iff neg_div fieldLe mul_add Real.pi_pos pr_iff isAppellHumbert_iff
  finrank_linearMap sq conj_mul' norm_smul conj_ofNat add_smul mk_eq_add_mul_I
attribute [local simp ←] exp_add mul_sum integral_conj Real.exp_add zsmul_eq_mul' map_zsmul

/-- Let f have no zero and f(l + z)/f(z) have constant logarithmic derivative for each l in the
lattice L. Then f(z + l) = f(z)·exp(B(l,z))·f(l)/f(0) for some real-bilinear B, complex-linear in z,
with Re B symmetric. -/
lemma exists_factor_of_automorphy (h0 : ∀ z, f z ≠ 0) (D : ∀ l : L, let g := (f <| l + ·) / f
  ∃ a : V →L[ℂ] ℂ, ∀ z, HasFDerivAt g (g z • a) z) : ∃ B : RealComplexForm V, (∀ᵉ (l ∈ L) (z),
    f (z + l) = f z * (B l z).exp * f l / f 0) ∧ ∀ u v, (B u v).re = (B v u).re := by
  choose a D using D
  obtain ⟨B, rfl⟩ : ∃ B : V →L[ℝ] _, (B ·.1) = a := let F := AddMonoidHom.mk' a (fun l m ↦
   (smul_right_inj (by aesop)).1 ((D _ 0).unique (by convert (D m 0).mul ((hasFDerivAt_comp_add_left
      ↑m).2 (D l _)) <;> ext <;> simp <;> grind))); ⟨((finBasis ..).ofZLatticeBasis
    ..).constrL (F ∘ finBasis ..), by simp [Int.cast_smul_eq_zsmul, ← map_sum]; tauto⟩
  exact (⟨B, ·, fun u v ↦ have t := eq_top_iff'.1 ‹IsFullRankLattice L›.2.1
    by induction t u, t v using span_induction₂ <;> simp_all; grind⟩)
    (by simpa [exp_neg,
    add_comm, field, *] using fun l ↦ have k z := (D l z).mul (-B l).hasFDerivAt.cexp
    (is_const_of_fderiv_eq_zero (⟨_, k ·⟩) (k · |>.fderiv.trans (by module)) · 0))

instance : CompactSpace (V ⧸ L.toAddSubgroup) :=
  ⟨range_mk.subst (isCompact_range_of_periodic L _ continuous_mk (by simp))⟩

omit [IsFullRankLattice L] in
lemma IsPosRiemann.nondegenerate : B.riemannForm.Nondegenerate := .ofSeparatingLeft fun u ↦
  (by simpa [·] using hp.1 u)

scoped instance IsAppellHumbert.isFullRankLattice_dualLattice :
  IsFullRankLattice B.dualLattice := by rw [RealComplexForm.dualLattice, copy_eq,
  ← (finBasis _ L).ofZLatticeBasis_span ℝ, dualSubmodule_span_of_basis _ hp.nondegenerate]; exact {}

include hB hf
omit hp

/-- For a theta function f of Appell–Humbert data (B, χ), the set of the absolute values
|exp(−B(a, a)/2)·f(a)|, a in V, is compact. -/
lemma IsAppellHumbert.isCompact_range_norm_thetaShift : IsCompact (.range (‖B.thetaShift · f 0‖)) :=
  isCompact_range_of_periodic L _
  (.norm (.mul (by fun_prop) (by simp [hf.1.continuous]))) (by simp_all [thetaShift_add_mem hf])

/-- Let f be a theta function for Appell–Humbert data (B, χ) on a lattice L in V, with Riemann
form E. If E(u, iu) ≤ 0, then f(tu) = exp(t²B(u, u)/2)·f(0) for all complex t. -/
lemma IsAppellHumbert.apply_smul_of_nonpos u (h : B.riemannForm u (I • u) ≤ 0) t : f (t • u) =
  (t * t * B u u / 2).exp * f 0 := by
  simpa [field, exp_neg] using liouville_theorem_aux (f := fun t ↦ exp (-t * t * _ / 2) * f (t • u))
    (by cases hf; fun_prop) (isBounded_iff_forall_norm_le.2 (.imp (by
    simp [upperBounds, thetaShift]; rintro C H ⟨⟩; grw [← H]; gcongr
    simp [mul_smul, hB.1, riemannForm] at *; nlinarith)
    (isCompact_range_norm_thetaShift hf).bddAbove)) t 0

/-- If a theta function f for Appell–Humbert data (B, χ) on a lattice L in V vanishes nowhere,
then the Riemann form of B is zero, χ = 1 on L, and f(z) = exp(B(z, z)/2)·f(0) for all z. -/
lemma IsAppellHumbert.eq_exp_of_ne_zero (h0 : ∀ z, f z ≠ 0) : B.riemannForm = 0 ∧
  (∀ l ∈ L, χ l = 1) ∧ ∀ z, f z = (B z z / 2).exp * f 0 :=
  have h z := (le_total ..).elim (apply_smul_of_nonpos hf z) fun _ t ↦ by simpa [exp_neg,
    field, *] using (hB.neg.apply_smul_of_nonpos ⟨hf.1.inv h0, by simp_all [hf.2, exp_add, exp_neg,
    field]⟩ z (by simpa) t).symm
  have q z := by simpa [*] using congr(‖$(h (I • z) 1)‖)
  ⟨LinearMap.ext₂ (have := q <| · + I • ·; by simp_all [riemannForm, smul_smul]; linarith), fun l ↦
    (by simpa [h0, by simpa using h l 1] using hf.2 l · 0), by simpa using (h · 1)⟩

omit hf

include hp

/-- For Appell–Humbert data with positive Riemann form, the twisted translations by the dual
lattice span the endomorphisms of the space of theta functions, whose dimension is positive
and has square the index of L in the dual lattice.

Known result: Frobenius' dimension formula and irreducibility of the theta group. -/
axiom IsAppellHumbert.finrank_sq_eq_relIndex
    {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L] {B : LatticeForm L} {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] : span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
  finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧ 0 <
  finrank ℂ (B.thetaSpace χ)

/-- Irreducibility: for Appell–Humbert data with positive Riemann form, a complex space of
functions that contains all twisted translates, by the dual lattice, of one non-zero theta
function contains every theta function.

Known result: Frobenius' dimension formula and irreducibility of the theta group. -/
lemma IsAppellHumbert.thetaSpace_le_of_thetaShift_mem (hf : f ∈ B.thetaSpace χ) (h : f ≠ 0) S (H :
  ∀ a ∈ B.dualLattice, B.thetaShift a f ∈ S) : B.thetaSpace χ ≤ S := (Projective.exists_dual_eq_one
  ℂ h).elim fun ℓ E g m ↦ by simpa [E] using! mem_span.1 (eq_top_iff'.1 finrank_sq_eq_relIndex.1
  ((ℓ.domRestrict _).smulRight ⟨g, m⟩)) ((S.submoduleOf _).comap (.applyₗ ⟨f, hf⟩)) (by aesop)

/-- Schur's lemma: for Appell–Humbert data with positive Riemann form, an endomorphism of the
space of theta functions that commutes with the twisted translations by the dual lattice is
a scalar. -/
lemma IsAppellHumbert.schur_lemma {Q : End ℂ (B.thetaSpace χ)} (h : ∀ a,
  Commute (thetaShiftEnd a) Q) : ∃ c : ℂ, Q = c • 1 := (Algebra.IsCentral.mem_center_iff ℂ).1
  (Subring.mem_center_iff.2 (Commute.span_left (by aesop) · (finrank_sq_eq_relIndex.1.ge ⟨⟩)))

lemma IsAppellHumbert.exists_theta_ne_zero : ∃ f ∈ B.thetaSpace χ, f ≠ 0 :=
  exists_mem_ne_zero_of_ne_bot (by grind [finrank_bot, → finrank_sq_eq_relIndex])

lemma IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice : ∃ N ≠ 0, ∀ a ∈ B.dualLattice, N • a ∈
  L := ⟨_, by nlinarith [hB.finrank_sq_eq_relIndex], fun _ ↦ (L.toAddSubgroup.nsmul_relIndex_mem ·)⟩
