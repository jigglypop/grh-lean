import Lib.General.Geometry.OpenSubfunctors
import Lib.Cohomology.ProperBaseChange.ValuativeDensity

/-! Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: One test covers all points; dévissage from representables to affinely covered
functors. -/

open Function Pi CategoryTheory CommAlgCat Envelope Filter Ideal IsLocalization Quot Ten PadicTest
  ValuationRing Limits ShortComplex Subfunctor Ideal.Quotient

attribute [-simp] Nat.cast_eq_zero isUnit_map_iff

variable {p} [ThePrime p] {C} [Category C] {A} [CommRing A] {ι : C ⥤ CommAlg A} [ι.Full]

attribute [local simp↓] smodEq_span_pow_iff_dvd

/-- an algebra with a point in some test has a point through which every point factors -/
instance exists_padicTest_cover : HasCoveringPoints algFunctor := .mk fun B c z ↦ by
  choose φ hφ k using fun d (z : B →+* ProdRing d) j ↦
    exists_isSolutionClosed ((evalRingHom _ j).comp z)
  let i d z j : {q : Ideal _ // IsCell p (_ ⧸ q)} := ⟨_, have h := k d z j; have hV := d.isCell j
      by refine @.mk _ _ _ h.1.isDomain ((@iff_dvd_total _ _ (_)).2 ⟨?_⟩) {
        haus' := ?_, prec' f e := by simpa [IsSolution, ← h.map_dvd_iff] using h.2 1 (·.casesOn p f)
                                       (by simpa [IsSolution] using hV.prec' _ (by simp_all
          [← h.map_dvd_iff]))} (h.isTest isTest_of_preValuationRing).1 ?_ <;>
        simp_all [← h.1.eq_iff, ← h.map_dvd_iff, dvd_total, hV.haus, hV.5]⟩
  exact ⟨_, (@cellPoint _ _ _ _ ⟨i c z.1.1.1 c.nonempty.some⟩ _ _ (·.2) fun _ ↦ algebraMap ..).2,
    fun d
    ⟨z⟩ ↦ have e x := funext (congr($(hφ d z.1.1 ·) x)); ⟨⟨.pi fun j ↦ (φ d z.1.1 j).kerLift.comp
    (evalRingHom (_ ⧸ ·.1) (i ..)), (z.1.2 · ▸ e _)⟩, congr(⟨$(ConcreteCategory.ext_apply e)⟩)⟩⟩

instance : algFunctor.Full := ⟨by tauto⟩

variable [ι.Faithful] [HasCoveringPoints ι] {Y}

