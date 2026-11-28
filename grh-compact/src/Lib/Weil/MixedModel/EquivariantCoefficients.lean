import Lib.SiegelWeil.StrongApproximation.EqualRankConstant
import Lib.Weil.DualPair.ThetaIntegralLaws

/-! Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

Part of: Singular forms are governed by their coefficients at unimodular indices (known result; see
Lib.SiegelWeil.SingularForms.SingularForms).

This file: Archimedean Tate integral of slices of a rapid datum converges and is rapid. Mixed-model
slice of a Schwartz-Bruhat datum as partial Fourier transform at places S. Finite slices of standard
framed data along an isotropic subspace. Unit law of a tame character;
idele of inverse uniformisers and its modulus. Fourier coefficient as functional of local datum,
laws under shears and centre. -/

open ENNReal Fintype IntegralFrame G stdLattice MatMul Matrix MeasureTheory SemilocalField Space
  Splitting

variable {E} [Field E] [CMType E] [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r]
  [Fintype r'] {s s' t t'} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} (A : W'.Splitting W Unit) (X :
  V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] (μ : NumberField.InfinitePlace E → ℤ)

variable {F : Type} [V : SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F} {p : Type} {T :
  Space E r t}

section

attribute [-simp] Prod.smul_snd

/-- The additive character y ↦ ψ_f(ȷαᾱσ(y)) of F, σ a chosen section of π onto the adeles
supported on S. -/
noncomputable def ReadsAt.ψ (h : ReadsAt S π) := (psi₀ E).compAddMonoidHom h.3.2.choose

/-- For an adapted splitting A, the images under π of the finite parts of the adelic frame (k,
ι, l) and its dual frame, as mutually inverse integral matrices over F. -/
noncomputable def adaptedFrame (h : ReadsAt S π) (A : W'.Splitting W r') [k : IsBaseAdapted A] :
  IntegralFrame F n' n r' := by
  constructor
  simp +arith [↓mul_eq_one_comm_of_card_eq _ n', A.card_eq, ← add_assoc]
  use ?_, ?_, by simpa [map_add, -RingHom.coe_comp] using
    congr((π.comp (.snd ..)).mapMatrix $A.sum_frame_mul_coord_eq_one)
  repeat cases k; simp_all [IsOrthoIntegral, IsIntMatrix, h.2, mul_mem, kCoord, iCoord, lCoord,
    star_mem_Ô, stdForm]

end

variable {E : Type} [Field E] [CMType E] {μ : NumberField.InfinitePlace E → ℤ} (𝔠 :
  SplitTameChar E μ)

variable {E n₀ a b m p : Type} [Field E] [CMType E] [WeilData E] [Fintype a] [Fintype m] {μ :
  NumberField.InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ} {r : m → ℤˣ} {X : Space E m r} {ρ M 𝒟}
  (h : IsEquivariantLift (b := b) 𝔠 X ρ M 𝒟) [Fintype p] [Fintype n₀] {s₀} {X₀ : Space E n₀ s₀}
  (H : X.Splitting X₀ p) (T : Matrix p p E)

include h
