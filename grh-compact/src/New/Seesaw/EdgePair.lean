import Lib.Weil.DualPair.TwoEdgesOnePair

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Finite part of the zero term; its frequency lies in the dual period lattice. Two lifts as
one arrow: weight-zero splitting, finite evaluation map and its equivariance. -/

noncomputable section

section

open stdLattice MatMul Matrix Prod Space

attribute [local simp ←] Matrix.map_mul RingHom.coe_snd Splitting.mixedTerm_zero

attribute [local simp] semichar Splitting.frameAt Splitting.finFrameVector omega_integrated
  mulVec_finVec finVec.eq_1 rep_apply_apply

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [Fintype n₀] [Fintype p] {s s₀}
  {V : Space E n s} {V₀ : Space E n₀ s₀} [WeilData E] (D : V.Splitting V₀ p)

/-- The map f ↦ zero term along D of v ⊗ f, where v is the Fock vacuum moved by a chosen real
element adapted to D: the finite part of the constant term. -/
@[local simp] def zeroTermFin := D.zeroTerm ∘L V.integrated (realWeil
  (blockU (D.exists_isAdapted_and_frame_eq 1).choose.1) vacVector)

end

open Finset Fintype Grading Kronecker Matrix Space Splitting

attribute [-simp] Unitary.mul_star_self_of_mem

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype
  ι'] [Fintype ι''] [Fintype X] [Fintype X'] [Fintype X''] [Fintype X₀] [Fintype q] {ε ε' ε'' s s'
  s''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') {Y'' : Grading V'' N X₀ s''} {w : ι → ℤ} (Y'' : Grading V'' N X₀ s'')

/-- For integer weights on the basis of V, with J pairing only opposite weights: a rational isometry
from V'' onto the span of the basis vectors of weight zero. -/
structure GradeZeroPart (V : Space E ι ε) (V'' : Space E _ ε'') (wt : ι → ℤ) where
  index : ι'' ↪ _
  mem_range_index incl : incl ∈ Set.range index ↔ wt incl = 0
  incl : Matrix ι _ E
  incl_eq_zero a b : wt a ≠ 0 → incl a b = 0
  gram_incl : inclᴴ * V.J * incl = V''.J
  grade_add a b : V.J a b ≠ 0 → wt a + wt b = 0

omit [WeilData E] in
lemma ratCoordMatrix_sum g : (V.sum V').ratCoordMatrix (.sum g) = fromBlocks
  (V.ratCoordMatrix g.1) 0 0 (V'.ratCoordMatrix g.2) := by simp [ratCoordMatrix_eq, sum, blockGL]

attribute [local simp] Fintype.card_subtype ratCoordMatrix_inclX diagonal_apply det_inclX entrywise
  inclMatrix ratCoordMatrix_sum

/-- The splitting of V over its weight-zero part V'' whose isotropic frame k consists of the basis
vectors of positive weight. -/
def GradeZeroPart.splitting (Z : GradeZeroPart V V'' w) : V.Splitting V'' {i // 0 < w i} :=
  have := congr((fun M ↦ (trace M, M * V.J⁻¹)) (V.J⁻¹ * $(show diagonal (if 0 < w · then 1 else 0) *
    V.J = V.J * diagonal fun i ↦ 1 - ite (0 < w i) 1 0 - ite (w i = 0) 1 0 by simp; grind
    [GradeZeroPart])))
  by use inclMatrix E (↑), V.J⁻¹ * inclMatrix E (@Subtype.val ι _), Z.incl <;> simp [↓gram_incl,
    Matrix.mul_assoc, Z.mem_range_index, V.isHermitian_J.inv.eq, ← @Nat.cast_inj E,
    ← Fintype.card_range Z.index, trace_mul_comm] at * <;>
    grind [GradeZeroPart, incl_eq_zero, star_zero, Fintype.sum_eq_zero]

/-- If V'' is the weight-zero part of V, all weights even, and Y' has a string of even length,
then Hom(X', V'') is the weight-zero part of Hom(V', V). -/
def GradeZeroPart.hom (Z : GradeZeroPart V V'' w) (hs' : Even s') (hw : ∀ i, Even (w i)) :
    GradeZeroPart (V'.hom V) ((stdSpace E X').hom V'') fun r ↦ w r.1 - Y'.gradeOf r.2 := by
  use Z.index.prodMap (.trans .inl Y'.indexEquiv.toEmbedding), ?_, Z.incl ⊗ₖ inclMatrix E
    (Y'.indexEquiv ∘ .inl) <;> simp [gram_incl, hom_J, Y'.J_inv_eq_gradedGram] <;> simp [gradedGram,
    reindex_equiv Y'.indexEquiv] <;> grind [incl_eq_zero, GradeZeroPart]

/-- The adelic map (T*, T') from V' to V⁻ ⊕ V'', for the frequency maps T : Y → Y' and T' : Y' →
Y'' with constant c. -/
def stackedT := fromRows (V.formAdjoint V' (Y.stringMap Y')) (Y'.stringMap Y'')

variable (X'' q) in
/-- Data for two consecutive lifts Y → Y' → Y'': an identification of the grade-zero part of V⁻
⊕ V'' with X⁻ ⊕ X'' plus q hyperbolic planes, compatible with U(X) × U(X₀) and with (T*,
T'). -/
structure ArrowPair where
  zeroPart : GradeZeroPart (flipSum V V'') (hypSum q (flipSum (stdSpace E X) (stdSpace E X'')))
    (Y.gradeOf ⊕ᵥ Y''.gradeOf)
  string_spec : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 ∧ Y'.c = Y.c
  even_card_add : Even (Fintype.card ι + Fintype.card ι'')
  embX : G (n := X₀) E 1 →* G (n := X'') E 1
  det_embX k : (embX k).det = k.det
  intertwines g k : fromBlocks (V.ratCoordMatrix (Y.inclX g)) 0 0
    (V''.ratCoordMatrix (Y''.inclX k)) * zeroPart.incl.map toAdele =
    zeroPart.incl.map toAdele * (G.sum (s := hypSigns q) (1, .sum (g.neg, embX k))).mat
  gradeOne : q ↪ {l // Y'.gradeOf l = 1}
  stackedT_apply a l : stackedT Y Y' Y'' (zeroPart.index a) l = ∑ k,
    ite (l = gradeOne k) ↑(zeroPart.incl (zeroPart.index a) (.inl (.inr k)) * Y'.c) 0

variable {Y Y' Y''} (D : ArrowPair X'' q Y Y' Y'')

attribute [local simp ←] Function.Embedding.toFun_eq_coe

attribute [local simp] Function.Injective G.blockEmb stringMap stringReversal Subtype.ext_iff
  stackedT flipSpace gradedGram hypSum

variable (Y Y' Y'') (H : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 ∧ Y'.c = Y.c)
  (H' : Even (Fintype.card ι + Fintype.card ι''))

/-- The pair data for strings of lengths s, s − 1 (even), s − 2: one hyperbolic plane, spanned
by the middle vectors z of Y and z'' of Y'', is removed. -/
def middlePair (h : s ≠ 1) :
  ArrowPair X₀ Unit Y Y' Y'' := let z _ := Sum.inl (Y.indexEquiv (.inr ⟨s / 2, by grind⟩))
  let z' _ := Sum.inr (Y''.indexEquiv (.inr ⟨s'' / 2, by grind⟩))
  let j := Sum.map (Y.indexEquiv ∘ .inl) (Y''.indexEquiv ∘ .inl)
  by use ⟨⟨z ⊕ᵥ z' ⊕ᵥ j, ?_⟩, ?_, fromCols (fromCols ((2 * N)⁻¹ • (inclMatrix E z - inclMatrix E
    z')) (inclMatrix E z + inclMatrix E z')) (inclMatrix E j), ?_, ?_, ?_⟩, H, H', .id _, ?_, ?_,
    ⟨fun _ ↦ ⟨Y'.indexEquiv (.inr ⟨s'' / 2, by grind⟩), ?_⟩, ?_⟩ <;> simp +zetaDelta
    [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y'.indexEquiv, Y.2, ↓reindex_equiv Y''.indexEquiv,
    ↓Y.formAdjoint_apply Y', Y''.2, apply_ite star] <;> grind [Y.3]

/-- The pair data for s = 1 and Y'' without string, N = pp̄: no plane is removed, and z/p is
adjoined to X₀ as last basis vector of X''. -/
def lastPair (e : p * star p = N) (h : s = 1) : ArrowPair (X₀ ⊕ Unit) Empty Y Y' Y'' := let j :=
    isEmptyElim ⊕ᵥ (Sum.inl ∘ Y.indexEquiv ∘ .inl ⊕ᵥ (.inr ∘ Y''.indexEquiv ∘ .inl ⊕ᵥ fun _ ↦
    .inl (Y.indexEquiv (.inr ⟨0, h.ge⟩))))
  by use ⟨⟨j, ?_⟩, ?_, of fun a b ↦ ite (a = j b) (ite (b = .inr (.inr (.inr ()))) p⁻¹ 1) 0, ?_, ?_,
    ?_⟩, H, H', .comp (G.blockEmb (e := .refl _) Sum.elim_one_one.symm) (.inl ..), ?_, ?_,
    .ofIsEmpty <;> simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y'.indexEquiv,
    Y.2, ↓reindex_equiv Y''.indexEquiv, ↓Y.formAdjoint_apply Y', Y''.2, apply_ite star,
    univ_eq_empty] <;> grind [Y.3]
