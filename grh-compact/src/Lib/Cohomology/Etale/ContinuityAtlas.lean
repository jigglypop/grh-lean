import Lib.Cohomology.Etale.TestEnvelope
import Lib.Cohomology.Etale.BijectiveComparisons
import Lib.General.Algebra.CechDescent
import Lib.Cohomology.Etale.Partitions

/-! Known result: Descent of torsion étale cohomology along v-covers, with excision, transfer and
limits. Here cohomology is defined as Ext of presheaves on rings whose local rings are valuation
rings of algebraically closed fields. Descent, excision, transfer and limits are proved from this
definition, and equality with étale cohomology is neither proved nor used. Source: Scholze,
Berkovich Motives, arXiv 2412.03382 (2024), Thm 4.1 and Lemmas 4.7, 4.8 (descent and limits from
finitary functors on test rings); Bhatt, Mathew, The arc-topology, Duke Math. J. 170 (2021), Prop
5.2, Thm 5.4; Stacks project, Tag 09YQ; Scholze, Étale cohomology of diamonds, 7.15-7.16.

This file: Cohomology turns filtered limits of relatively affine functors into colimits; base change
functors. -/

open CategoryTheory Limits IsLimit colimit Functor essImage Over Comma Subfunctor Subalgebra Algebra
  CostructuredArrow.CreatesConnected Types FilteredColimit Preorder


attribute [local simp] OverMorphism.ext_iff fibreProd
variable {X Y W : PointFunctor} (u : W ⟶ X) (s : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false

/-- For s: X → Y, the base change functor from functors over Y to functors over X, sending E → Y
to X ×_Y E → X. -/
def pullbackOver : Over Y ⥤ Over X := .mk (.mk <| fibreProd.fst s ·.3)
  fun f ↦ homMk (.mk fun _ ↦ ↾(⟨(_, f.1 _ _), congr(($f.w) _ _) ▸ ·.2⟩))

instance : (pullbackOver s).IsRightAdjoint := ⟨_, ⟨(mapPullbackAdj s).ofNatIsoRight
  (NatIso.ofComponents fun _ ↦ isoMk isPullback_fibreProd.isoPullback).symm⟩⟩

variable {Λ R} {S : CommRingCat} (s : X ⟶ reprBy R) {T} {q : X ⟶ Y} {α} [Preorder α]
  {V : α → Subfunctor Y} (hV : Antitone V)

