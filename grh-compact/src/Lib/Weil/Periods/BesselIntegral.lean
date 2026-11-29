import Lib.Weil.Periods.DegreeOfT
import Lib.Weil.CompactLift.BranchingPeriod

/-! Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: Heisenberg cocycle and translations on Hom in rational coordinates; kernels and
theta-lift predicate. Eichler maps; integral over the Bessel quotient reduced to the definite
unitary quotient. -/

open MatMul Space Matrix MeasureTheory Measure Subgroup Fintype
variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] {ε ε'} {V : Space E ι ε}
  {V' : Space E ι' ε'} [A : WeilData E] (x y) (a : ∀ n [Fintype n], AutChar E)

/-- The additive map y ↦ x'⁻¹ y x, taking an adelic matrix V → V' in rational coordinates to its
coordinates in the adelic frame of Hom(V, V'). -/
noncomputable def Space.homAtPoint (V : Space E ι ε) (V' : Space E _ ε') := show Matrix ι' ι
  (𝔸 E) →+ _ from .mk' (matToVec <| V'.x⁻¹.1 * · * V.x.1) (by simp)

variable (V V') in
/-- The Heisenberg bicharacter β of Hom(V, V') evaluated at two adelic matrices x, y given in
rational coordinates. -/
noncomputable abbrev Space.homBicharacter :=
  (adelicHeis E (homSigns ε ε')).β (V.homAtPoint V' x) (V.homAtPoint V' y)

/-- The representation `pairWeil` of U(V) × U(V′) on 𝒮(Hom(V, V′)) with twist (a ι)(det h)·(a
ι′)(det g)⁻¹, where ι, ι′ index the bases of V, V′. -/
noncomputable abbrev Space.twistedPairWeil := pairWeil V V' (a ι) (a ι')

lemma Space.homBicharacter_eq : V.homBicharacter V' x y = stdAddChar E
  (toAdele (A.j / 2) * (V.formAdjoint V' y * x).trace) := by simp [homBicharacter, adelicHeis,
  homAtPoint, kronecker_mulVec_eq_matToVec, formAdjoint, map_J_inv, map_J, V.x.1.trace_mul_cycle']

lemma Space.finCoord_homAtPoint : finCoord (V.homAtPoint V' x) =
  matToVec (A.α⁻¹.1 • (V'.xFin⁻¹.1 * x.map Prod.snd * V.xFin.1)) :=
  funext (by simp [homAtPoint, matToVec, xFin, Matrix.mul_apply, Prod.snd_sum, ← map_inv])

/-- The Heisenberg operator ϱ on 𝒮(Hom(V, V′)) at the frame coordinates `Space.homAtPoint` of an
adelic matrix x : V → V′ given in rational coordinates. -/
noncomputable abbrev Space.homHeisOp := (V.hom V').ϱ (V.homAtPoint V' x)

namespace Grading

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [Fintype X] {s} {ε : _} {N} {V : Space E ι
  ε} (Y : Grading V N X s)

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

attribute [local simp] HasDegreeGe mul_assoc eichlerMap

/-- The rational points are cocompact in the adelic Bessel subgroup B of Y: there is a compact C
⊆ B such that every g ∈ B has a rational γ ∈ B with γg ∈ C. -/
lemma isCocompact_ratBessel : (Y.ratBessel.subgroupOf Y.besselGroup).Cocpt := by
  choose A hA q hq using by simpa [ratAdeles, AddSubgroup.Cocpt, -Prod.forall] using
    IsCovolOneLattice.exists_compact_cover (ratAdeles E)
  choose D hD δ hδ hd using (stdSpace E X).exists_isCompact_of_definite
  obtain ⟨⟨p, _, u, x⟩, _, K, H⟩ := Y.exists_besselGroup_proj, V.exists_isCompact_of_bounded_frame
    ((hA.insert 1).insert 0).matrix (unitriangular (-Y.gradeOf ·) E)
  refine ⟨_, (K.mul (hD.image_auto Y.inclX)).preimage_val, fun g ↦ ?_⟩
  have s := Y.inclX_mem_ratBessel (hδ (p g))
  have hn := Y.mem_unipotent.1 (inv_mem (u (⟨_, s.2⟩ * g))); set n := V.ratCoordMatrix _
  have a i k := WellFounded.fix_eq (@Finite.to_wellFoundedLT _ _ (.lift Y.gradeOf)) (fun i γ ↦
    ite (-Y.gradeOf k ≤ -Y.gradeOf i) (diagonal 1 i k) (q (∑ l,
    (n - 1) i l * dite (Y.gradeOf l < _) ((↑) ∘ γ l) fun _ ↦ 0))) i
  have t i k h := a i k ▸ ite_eq_left h
  have ⟨x, e⟩ := (isUnit_iff_isUnit_det _).2 (det_eq_one_of_unitriangular t ▸ isUnit_one)
  have ⟨β, b, c⟩ := H _ ⟨x, mem_agreeWithOneOn.2 (e ▸ t)⟩ (fun i ↦ by
    clear_value n; clear * - a hn hq e; simp at hn
    simp +contextual [↓← congrFun₂ e, ite_eq_left_iff.2, sub_mul, mul_apply, *, -e] at a ⊢
    grind [sum_eq_single i] : n * _ ∈ _)
  have m := Y.ratBessel.mul_mem ⟨⟨β, rfl⟩, by clear * - c; simp_all [mem_besselGroup_iff, ratEmbed,
    U.map, ratCoordMatrix]⟩ s
  exact ⟨⟨_, m.2⟩, m, _, b, _, ⟨_, hd (p g), rfl⟩, by simp [*]⟩

attribute [local grind] gradeOf_stringReversal gradeOf_inl Finset.sum_eq_zero

/-- The measure on the Bessel (Fourier–Jacobi) subgroup B of Y that computes integrals over the
quotient of B by its rational points: Haar measure times a chosen cutoff. -/
noncomputable abbrev besselMeasure := (Y.ratBessel.subgroupOf Y.besselGroup).qms haar

instance isFiniteMeasure_besselMeasure : IsFiniteMeasure Y.besselMeasure :=
  isFiniteMeasure_quotMeasure_of_cocompact _ Y.isCocompact_ratBessel

instance : @IsMulRightInvariant Y.besselGroup _ _ haar :=
  isMulRightInvariant_of_finite_covolume Y.isFiniteMeasure_besselMeasure

