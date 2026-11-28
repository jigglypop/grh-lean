import Lib.LocalGL.TraceFormula.TraceComparison
import New.Trace.GoodIdempotent
import New.Rows.MemberKernels

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

This file: Names for index sets, characters, moduli and polynomials of the comparison construction.
Column counts of the weight add up to w_j − j − ⌊(t+k−1)/2⌋. Index sets, determinant data and
coefficient vectors for the one-line identity. Degree, denominator and size of coordinates of the
determinant product in Weyl's lattice. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module

namespace Data

/-- The modulus ϖ^c, the c-th power of the product ϖ = `piGBar` of the chosen places. -/
abbrev untwistedModulus {P : Parameters} (D : Data P) := (D.𝔪 .one · false)

lemma ideal_untwistedModulus_eq_span {P : Parameters} (D : Data P) {c} : (D.untwistedModulus
  c).ideal = span {D.piGBar ^ c} := by simp [levelModulus, ← span_singleton_pow, span_piGBar]; rfl

instance {P : Parameters} (D : Data P) : NeZero D.m := .of_gt D.le_m

/-- The index set with 2m + m elements, in two blocks, of the space of signature (2m, m) on which
`carrierForm` lives. -/
abbrev CarrierIndex {P : Parameters} (D : Data P) := Fin (2 * D.m) ⊕ Fin D.m

/-- The index set, with 6m + 1 elements, of the definite space I♭ = I_{6m+1}. -/
abbrev FlatIndex {P : Parameters} (D : Data P) := Fin (6 * D.m + 1)

/-- The index set of V°: the r indices of W_j and t − 9m − 1 − r further ones. -/
abbrev SmallIndex {P : Parameters} (D : Data P) := D.RowIndex ⊕ Fin (D.t - 9 * D.m - 1 - D.r)

/-- The set of classes of U(V°) at principal level ϖ²: double cosets of U(V°)(𝔸_f) by the
rational points and the congruence subgroup modulo ϖ². -/
abbrev SmallClasses {P : Parameters} (D : Data P) :=
  StdClasses (principalLevel D.SmallIndex (D.piGBar ^ 2))

variable {P : Parameters} (D : Data P) in
/-- For a natural number i, the basis index of Y₀ whose number under `Data.basisNumber` is min(i, r
− 1). -/
def basisVec i := D.basisNumber.symm ⟨i ⊓ (D.r - 1), by grind⟩

variable {P} (D : Data P) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)

/-- Pairs of a class of U(I_{6m+1}) at principal level (π̄₀π̄₁)² and, for each infinite place,
𝗁′ = h₂ − ⌊(t+1)/2⌋ lists of 2m row indices among 6m + 1. -/
abbrev LineChoice := StdClasses (principalLevel D.FlatIndex (D.piGBar ^ 2)) × (D.Φ →
  Fin D.reducedHalfGap → Fin (2 * D.m) → D.FlatIndex)

/-- A chosen invertible matrix over E whose rows lie in the lattice at the class of i and whose
entries are small at every complex embedding (`Space.exists_short_basis_stdSpace`). -/
def shortRows (i : D.LineChoice) :=
  (Space.exists_short_basis_stdSpace P.cycloConductor_mem_different i.1.out).choose.1ᵀ

variable {D}

/-- The index set of the padding I_j⁻ ⊕ I_{3m−j} of W_j: a block of j elements and a block of 2m
+ (m − j) elements. -/
abbrev PadIndex := Fin j ⊕ Fin (2 * D.m + (D.m - j))

/-- The index set of V″: the r indices of W_j, the padding `Data.PadIndex` and the indices of I♭. -/
abbrev BigIndex := (D.RowIndex ⊕ PadIndex j) ⊕ D.FlatIndex

/-- The map from i < m to R ⊕ Pad(j): the i-th index of the block of j elements of the padding
if i < j, else `Data.basisVec`(k + i − 1). -/
def negIndex (i : Fin D.m) := if h :
  _ then @inr _ (PadIndex j) (inl ⟨i, h⟩) else inl (D.basisVec (D.posRank i))

/-- The j-th auxiliary pair `Data.auxPair` at the trivial twist. -/
abbrev untwistedAuxPair := D.auxPair .one j

/-- The index set of determinants at τ: one for each column of length h < k+j−1 of the weight k⁺
of `Data.untwistedAuxPair`, and h′ (`Data.reducedHalfGap`) further ones. -/
abbrev DetIndex τ :=
  (Σ h : Fin (D.posRank j), Fin ((untwistedAuxPair j).colsPlus τ h)) ⊕ Fin D.reducedHalfGap

/-- The natural number j + ⌊(t + k − 1)/2⌋, the exponent of υ = `upsilonU1` in the character on V″
for the
j-th lift. -/
abbrev bigCharExp := j + (D.t + D.k - 1) / 2

/-- The choices indexing the functions F♮: a matrix modulo M² with 3m rows and columns
`Data.BigIndex`, M the product of the places `Data.chosen`, and an element of `Data.LineChoice`. -/
abbrev MemberIndex :=
  Matrix D.CarrierIndex (BigIndex j) (D.untwistedModulus 2).ResRing × D.LineChoice

/-- The index set of the definite space L⁺ = I_{3m−j} ⊕ I_{6m+1} ⊕ I_{3m}. -/
abbrev LPlusIndex := Fin (2 * D.m + (D.m - j)) ⊕ D.FlatIndex ⊕ D.CarrierIndex

/-- The bijection of index sets that regroups W_j ⊕ I_j⁻ ⊕ L⁺ as I_{3m} ⊕ (W_j ⊕ I_j⁻ ⊕ I_{3m−j}
⊕ I_{6m+1}). -/
def regroupEquiv : D.RowIndex ⊕ Fin j ⊕ LPlusIndex j ≃ D.CarrierIndex ⊕ BigIndex j := ((sumComm
  ..).trans ((sumAssoc ..).trans ((sumAssoc ..).trans (sumCongr (.refl _) (sumAssoc ..))))).symm

/-- The 2m-row matrices at τ: for length h < k+j−1, row a is vector h+a of W_{j,+}, or a of
I_{3m−j} on overflow; otherwise the chosen rows of τ(Y), on I_{6m+1}. -/
def detRows i (Y : _ := D.shortRows i) τ : DetIndex j τ →
  Matrix (Fin (2 * D.m)) (Fin (D.posRank j) ⊕ LPlusIndex j) ℂ := (fun h ↦
  (inclMatrix ℂ fun a ↦ dite _ (inl ⟨h.1 + a, ·⟩) fun _ ↦ inr (inl (a.castAdd _)))ᵀ) ⊕ᵥ fun k ↦
  fromCols 0 (fromCols 0 (fromCols ((Y.map (Φ τ)).submatrix (i.2 τ k) id) 0))

attribute [local grind .] reducedHalfGap auxPair rowParameter

attribute [local simp↓] card_rowIndex detRows Matrix.mul_apply inclMatrix ite_apply

open Norms.L2Operator

variable (i : D.LineChoice) (Y : Matrix _ _ D.E) (φ : ℂ →+* ℂ)
