import Lib.DiscreteSeries.Theta.JointHarmonicExists
import Lib.Weil.Fock.OscillatorPair
import Lib.DiscreteSeries.Rigidity.KernelFixes
import Lib.DiscreteSeries.Theta.JointHarmonicUnique
import Lib.Weil.DualPair.FourierCoefficient
import Lib.Adelic.CuspForms.ReproducingKernel

/-! Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.

This file: Theta lifts with joint harmonic data carry discrete series forms to the corresponding
type. -/

noncomputable section


open NumberField MeasureTheory Matrix ComplexConjugate MvPolynomial Fintype Norms.L2Operator
  Classical Complex CompactlySupported Set Heisenberg.IsVacuum
variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [Fintype n'] [Fintype ι] {s : n → _} {t : n' → _} (γ γ' : InfinitePlace E → ℤ)
  (l : _ → n → ℤ) (l' : _ → n' → ℤ) {η : ι → _}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

/-- e is a cusp kernel of order 0; ∫ ⟨Φ, Ω(x,1)Φ⟩ ē(x)/e(1) dx ≠ 0; for theta kernels over Ω,
lifts of forms of type e by Φ⊗f with a level have type e', and lifts by v⊗f, v polynomial,
are R(α_v) of them, α_v in C_c. -/
structure IsHalfEdge where
  isCuspKernel_source : IsCuspKernel 0 e
  inner_ne_zero : ∫ x, realInner Φ (Ω (x, 1) Φ) * (conj (e x) / e 1) ≠ 0
  lift_isForm_and_eq_realConv : ∀ v ∈ range (polyVector _), ∃ α : C_c(_, ℂ), ∀ {V : Space E ι η} {S
    T y f} (Θ : ThetaKernel _ S T), (∀ x y v f, Θ.ω ((x, 1), y, 1) (V.integrated v f) =
    V.integrated (Ω (x, y) v) f) → S.IsForm e y → let F := S.lift Θ (V.integrated Φ f) y; (∀ K :
      OpenSubgroup _, HasLevel F K → T.IsForm e' F) ∧ S.lift Θ (V.integrated v f) y = realConv α F

/-- Φ is a half edge for Ω with kernels e, e', and also for Ω with its two groups exchanged with
kernels conj(e'), conj(e). -/
structure IsEdge extends IsHalfEdge Ω e e' Φ where
  swapped : IsHalfEdge (Ω ·.swap) (star e') (star e) Φ

/-- The element −l if the Boolean d is true, and l otherwise. -/
abbrev negIf {α} [Neg α] d (l : α) := cond d (-l) l

/-- The parameters l (signs s) and l' (signs t) correspond: at each infinite place w, l'_w and
−l_w match for signs t, s and weights γ_w, −γ'_w (`IsMatch`). -/
def ParamsCorrespond s t := ∀ w, IsMatch (.std t s (γ w) (-γ' w)) (l' w) (-l w)

/-- The product over the infinite places w of chosen joint harmonic polynomials (`IsJointHarmonic`;
arbitrary where none exists) for signs t, s and parameters l'_w, −l_w, each in the variables of
w. -/
def jointHarmonic {E n n' : Type} [Field E] [NumberField E] [Fintype n] [Fintype n']
    (γ γ' : InfinitePlace E → ℤ) (l : _ → n → ℤ) (l' : _ → n' → ℤ) s t := ∏ w,
  (epsilon (IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w))).rename (w, ·)

variable {γ γ' l l' Ω} {π π' Φ : _ → _} [Nonempty n] [Nonempty n']
attribute [local simp] realConv rep_apply_apply realPairWeil pairHomInf realWeil_piTensor mul_assoc
  ContinuousMultilinearMap.map_smul_univ

/-- In positive ranks, if each Φ_w is a joint harmonic (`IsJointHarmonic`) with parameters l'_w,
−l_w for `FockDualPair.std` t s γ_w (−γ'_w), the Fock vector of ∏_w Φ_w (separate variables per
place) is a `IsEdge` for `realPairWeil` γ γ' with kernels `typeKernel` of l, l'.

Known result: Joint harmonics and global theta lifts between discrete series types. -/
axiom isEdge_of_isJointHarmonic
    {E : Type} {n : Type} {n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ} {γ : NumberField.InfinitePlace E → ℤ} {γ' : NumberField.InfinitePlace E → ℤ} {l : NumberField.InfinitePlace E → n → ℤ} {l' : NumberField.InfinitePlace E → n' → ℤ} {Φ : NumberField.InfinitePlace E → MvPolynomial (n' × n) ℂ} [Nonempty n] [Nonempty n'] (hΦ : ∀ w, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (Φ w)) : IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) ↑(∏ w, rename (w, ·) (Φ w))

/-- Let n, n' ≥ 1. If l, l' correspond for the weights γ, γ' and signs s, t, the Fock vector of
the product `jointHarmonic` of joint harmonics is an edge e_l → e_{l'} for the real Weil
representation of weights γ, γ'. -/
lemma ParamsCorrespond.isEdge_jointHarmonic (h : ParamsCorrespond γ γ' l l' s t) :
  IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) (jointHarmonic γ γ' l l' s t) :=
  isEdge_of_isJointHarmonic (epsilon_spec <| h · |>.exists_isJointHarmonic)
