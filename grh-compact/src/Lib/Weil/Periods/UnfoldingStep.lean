import Lib.Weil.DualPair.TwoEdgesOnePair

/-! Known result: the transfer of Bessel and Fourier–Jacobi periods under a theta lift (one
unfolding step). This file treats unitary pairs and hook orbits with a definite complement, with the
Bessel and Fourier–Jacobi cases together. The period is taken against any continuous automorphic
function with the generic unipotent character, for a rapidly decreasing form, with absolute
convergence. Source: B. Wang Peng Jun, Global theta lifting and automorphic periods associated to
nilpotent orbits, J. Number Theory 271 (2025) 122–149, Prop. 3.2 and Thm. 4.5; for the local case,
R. Gomez, C.-B. Zhu, GAFA 24 (2014) 796–853; for unitary hooks, M. Furusawa, K. Morimoto, Math. Ann.
391 (2025) §3.

This file: Surviving rational orbit by Witt's theorem, its stabiliser, twists killing other terms.
Constant terms along graded isotropic subspaces: substitution rules, Fourier expansion, next generic
function. One unfolding step transferring Bessel or Fourier-Jacobi periods across a theta lift. -/

noncomputable section

section

open Finite Finset MatMul Matrix Space WeilData

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero IsOrderedRing.toIsStrictOrderedRing

attribute [-simp] Matrix.one_apply

attribute [local grind] HasDegreeGe sum_eq_zero Grading.hasDegreeGe_neg_one_stringMap
  Grading.gradeOf_stringReversal Matrix.sub_apply star_zero

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' (s - 1)) [WeilData E]

/-- β(Tu, T) = β(wu, w) for every unipotent u with u − 1 of degree ≥ 2 and w(u − 1) of degree ≥
1 for target weights D; T = `Grading.stringMap`. -/
abbrev Grading.Survives D w := ∀ u ∈ Y.unipotent,
  HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1) ∧ HasDegreeGe D Y.gradeOf 1
  (w * (V.ratCoordMatrix u - 1)) → V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u)
  (Y.stringMap Y') = V.homBicharacter V' (w * V.ratCoordMatrix u) w

attribute [local simp] HasDegreeGe Fin.val_inj mulVec_neg mul_vecMulVec eichlerMap mul_sub star_form

end

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

open Matrix QuotientAddGroup Subtype WeilData Function Space Splitting Circle Set Heisenberg MatMul
  MeasureTheory Subgroup MulAction ProbabilityTheory ENNReal ContinuousLinearMap
variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s : ℕ} {s' : ℕ} {N : E} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (d : ι' → ℤ) [WeilData E]
  (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

omit [WeilData E] in
lemma Space.mul_mem_ratMatrices {γ δ w} : γ ∈ V.Γ → δ ∈ V'.Γ → w ∈ ratMatrices E ι' ι →
  V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ) ∈ ratMatrices .. := by simp +contextual [Γ,
  ratCoordMatrix, ratEmbed, ratMatrices, U.map, comm, ← Matrix.map_mul]

/-- The rational points of U(V) whose matrix in rational coordinates lowers no d-grade, that is,
has entry (i, j) zero whenever d(i) < d(j). -/
def Space.ratParabolic (V : Space E _ ε') :=
  V.Γ ⊓ (parabolic (-d ·)).comap V.ratCoordMatrix.toHomUnits

namespace Grading

variable {d} {α} {f} {Y} {P : G E ε → ℂ} {Y' : Grading V' N X' (s - 1)}
  (hd : ∀ b, d (Y'.stringReversal b) = -d b) {γ x : G E ε} {δ : G E ε'}

instance : Countable (_ ⧸ Y.nonnegMaps d) := Quotient.countable

include hd

omit hd

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N X s} (Y' : Grading V' N X' (s - 1)) {P : G E ε → ℂ} [WeilData E]
  (α : (n : Type) → [Fintype n] → AutChar E) (Φ : 𝒮 (V.hom V')) (hP : Y.IsGeneric P) (x : G E ε)
  {y : G E ε' → ℂ} (hy : V'.IsAutomorphic y) (hy' : V'.IsRapid y) (d : ι' → ℤ)

attribute [local simp] compHom_smul_def mul_assoc

instance : MulAction (Y.ratBessel × V'.ratParabolic d) (_ ⧸ Y.nonnegMaps d) := by
  refine' { smul γ := map _ _ (.mk' (⟨_, mul_mem_ratMatrices γ⁻¹.1.2.1 γ.2.2.1 ·.2⟩) _) fun _ h ↦
    (by apply HasDegreeGe.mul (d := 0) (fun _ _ _ ↦
    γ.2.2.2 (by lia)) (h.mul (Y.hasDegreeGe_zero_of_mem_besselGroup γ⁻¹.1.2.2)
    le_rfl) le_rfl), .. } <;> simp [forall_mk, HSMul.hSMul]

include hP hy

include hy'

