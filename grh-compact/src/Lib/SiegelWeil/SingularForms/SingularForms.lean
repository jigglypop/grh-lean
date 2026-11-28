import Lib.Weil.DualPair.PairSumNegation
import Lib.SiegelWeil.SingularForms.AdaptedHom

/-! Known result: Singular forms are governed by their coefficients at unimodular indices. The
setting here is adelic, unitary and not holomorphic, and singularity comes from one split place.
Only the vanishing half is proved, by induction on the index of a lattice in its dual. Source: E.
Freitag, Singular Modular Forms and Theta Relations, Lecture Notes in Math. 1487, Springer 1991; see
also J.-S. Li, Automorphic forms with degenerate Fourier coefficients, Amer. J. Math. 119 (1997).

This file: Adapted hyperbolic splittings compose, reindex and factor in stages. Coefficient at a
degenerate index; definition of invariance under the radical at split places. Fourier expansion
along a larger isotropic space; coefficient vanishes with singular-index ones. Singular forms:
coefficients vanish if unimodular ones do, by induction on lattice index. -/

noncomputable section

section

open Matrix Space Splitting Fintype Equiv
variable {E : Type} [Field E] [CMType E] [WeilData E] {n m p q n₁ : Type} [Fintype n] [Fintype m]
  [Fintype p] [Fintype q] [Fintype n₁] {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t}
  {V : Space E n s} (D : V'.Splitting V p) [h : IsBaseAdapted D]

instance : IsBaseAdapted D.symm := ⟨h.1.of_eq_submatrix_mul (.map .swap _) .one (by aesop)⟩

attribute [local simp] kAdelic lAdelic iAdelic Splitting.comp hypSum Space.ratMap

open MatMul

instance {r} {W : Space E n₁ r} {A : V.Splitting W q} [h' : IsBaseAdapted A] :
  IsBaseAdapted (D.comp A) := ⟨(h.1.mul (.block_diag .one h'.1)).of_eq_submatrix_mul
  (sumAssoc .. ∘ .map (sumSumSumComm ..) _) .one (by aesop)⟩

end

namespace Space.Splitting

open Matrix MatMul WeilData

section

variable {E n n₂ p : Type _} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n₂] [Fintype p]
  {s : n → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s} {W₂ : Space E n₂ s₂}
  {W₀ : Space E _ (hypSigns p ⊕ᵥ s₂)} (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)
  (T : Matrix p p E) (f : G E s → ℂ)

omit [WeilData E] in
@[simp] lemma symm_adelic (A : W.Splitting W₂ p) : A.symm.kAdelic = A.lAdelic ∧ A.symm.iAdelic =
  A.iAdelic ∧ A.symm.lCoord = A.kCoord ∧ A.symm.iCoord = A.iCoord ∧ A.symm.symm = A := by tauto

omit [WeilData E] in
@[simp] lemma comp_lCoord : (A.comp B).lCoord =
  fromRows A.lCoord (B.lCoord * A.iCoord) := by simp [lCoord, iCoord, comp_kAdelic]

end

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n₁]
  [Fintype n₂] [Fintype p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E _ (hypSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}
  {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {D : W.Splitting W₁ p}
  (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ} {T : Matrix p p E}
  (hf : IsAutFunction W f)

/-- The shift u ↦ u − k_B xᴴ of the isotropic vector u of A by the frame of B: a central element of
the radical for the opposite of A followed by B. -/
def shearElt (B : W₀.Splitting W₂ p) x := (A.symm.comp B).radicalCentre (fromBlocks 0 x 0 0)

attribute [local simp] AddChar.map_add_eq_mul fromBlocks_add Matrix.map_neg trace
  comp_kAdelic radicalElt_mul_iAdelic
  radicalElt_mul_kAdelic shearElt mem_ratMatrices mul_assoc ratAdeles sub_eq_add_neg

lemma actsOnFrame_shearElt (B : W₀.Splitting W₂ p) x :
  (A.comp B).ActsOnFrame (A.shearElt B x) (fromBlocks 1 0 (-xᴴ) 1) := by aesop

include hD hf

end Space.Splitting

open AddSubgroup Matrix Circle RingHom NumberField WeilData G Gf Space Splitting Prod MatMul
  stdLattice
variable {E n n₁ n₂ p : Type} [Field E] [CMType E]
  [Fintype n] [Fintype n₁] [Fintype n₂] [Fintype p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ}
  (S : Set (FinPlace E)) {W : Space E n s} {W₁ : Space E n₁ s₁} {f : G E s → ℂ}
  {D : W.Splitting W₁ p} (hK : HasLevel f (Kf E n ⊓ supportedOn n S)) (hf : IsAutFunction W f)

attribute [-instance] Prod.instNonAssocRing

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {s : n → ℤˣ}
  (S : Set (FinPlace E))

/-- The ring of adeles that are integral at the places of S ∪ S̄. -/
def closureIntegers : Subring (𝔸 E) := by
  use! {x | (idemAdele S.conjClosure * x).2 ∈ Ô E} <;> simp [Ô, idem_apply, ite_mem] <;> bound

/-- The endomorphism of the adelic unitary group that keeps the components on S ∪ S̄ and
replaces all others by 1. -/
def closurePart : G E s →* G E s := .prodMap 1 (componentOn n S)

end

variable {S}

@[simp high] lemma idemAdele_cj_mul_self : idemAdele S.conjClosure * idemAdele S.conjClosure =
  idemAdele S.conjClosure := by simp [idem_mul_self]

@[simp] lemma star_idemAdele_cj : star (idemAdele S.conjClosure) =
  idemAdele S.conjClosure := by aesop

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Set (FinPlace E)} in
instance : IsStarStable (closureIntegers S) := ⟨(by simpa [closureIntegers] using star_mem_Ô ·)⟩

@[simp] lemma mat_closurePart g : (closurePart (s := s) S g).mat =
  idemAdele S.conjClosure • g.mat + (1 - idemAdele S.conjClosure) • 1 := by
  ext <;> simp [closurePart, componentOn, U.cutAt, cutGL] <;> bound

variable [WeilData E]

variable (E) in
/-- The idele ȷκκ̄, with κ = `WeilData.scaleIdele`; its finite part is ȷαᾱ. -/
def invDifferentIdele :=
  .map (toAdele (E := E)) (.mk0 (j : E) j_ne_zero) * scaleIdele E * star (scaleIdele E)

/-- Siegel's T[γ] = γᴴTγ for a rational matrix T and an adelic matrix γ, divided by the idele δ
= ȷκκ̄ (`invDifferentIdele`). -/
def siegelBracket (T : Matrix p p E) γ := (invDifferentIdele E)⁻¹.1 • (γᴴ * T.map toAdele * γ)

lemma star_invDifferentIdele_inv : star (invDifferentIdele E)⁻¹.1 = -(invDifferentIdele
  E)⁻¹.1 := by simp [invDifferentIdele, mul_left_comm]

attribute [local simp] actsOnFrame_shearElt smul_smul mul_sub sub_mul stdAddChar star_mem_Ô
  siegelBracket

attribute [-simp] map_smul

include hK hf
