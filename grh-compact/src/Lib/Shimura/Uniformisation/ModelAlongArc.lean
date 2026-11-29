import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.ThetaNormality.RiemannRelation
import Lib.Shimura.Extension.ArcExtension

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Linear maps to the torsion module come from finite-adelic matrices. Objects modelled on
theta tori: uniformisation, torsion points, Weil pairing, multiplier. Isogenies of modelled PEL
abelian varieties correspond to rational matrices. Analytic families of period maps; theta
coordinates vary holomorphically after scaling. Uniformisation of the generic fibre extends over a
valuation ring by properness. -/

open Set Matrix NumberField CategoryTheory Complex LinearMap Submodule LineBundle AlgebraicGeometry
  Polynomial AddChar IsIntegrallyClosed Category Function ValuativeArc
variable {E n} [Field E] [NumberField E] [Fintype n] (φ : (n → E) →ₗ[𝓞 E] AdelicTorsion E n)

variable {E : _} [Field E] [CMBase E] {D : PEL E} {Z τ} {X :
  ThetaFamily D Z τ} {O} [CommRing O] [ValuativeArc O] (y
  : ThetaObject X (Spec ⟨O⟩)) {g ℓ V} [FinComplexSpace V] (Y : PeriodMap D g ℓ V)

/-- A model of y on (g, ℓ): a polarised period map and an O_E-linear uniformisation with the
period lattice as kernel, giving theta coordinates and the level points; O_E → ℂ is Φ_{v₀}. -/
structure ThetaObject.TorusModel where
  baseHom_eq c : algebraMap O ℂ (y.baseHom c) = Φ v₀ c.val
  uniformisation : Uniformisation y.groupScheme V
  (χ θ) hasThetaCoords :
    HasThetaCoords uniformisation.L (atGeneric uniformisation.expMap) y.lineBundle Y.B χ θ
  equivariant (c : 𝓞 E) w : uniformisation.expMap (Y.Q (cmEmbedding c.val • w)) =
    c • uniformisation.expMap (Y.Q w)
  level_eq l : y.levelPoints l = uniformisation.expMap (Y.torsionLift l)
  lattice_eq : uniformisation.L = Y.periodLattice

namespace ThetaObject.TorusModel

variable {y Y} (m : y.TorusModel Y)

/-- The map π of a model m, from (E ⊗ ℝ)ⁿ to the sections of A over O: the period map Q followed
by the uniformisation. -/
noncomputable def π w := m.uniformisation.expMap (Y.Q w)

/-- Let O be a valuation ring with fraction field ℂ and φ : O → ℂ a ring homomorphism. For some
unit ε of Ẑ, every value ψ_f(t) lies in O and φ sends it to ψ_f(εt). -/
lemma exists_unit_on_roots_of_unity (φ : O →+* ℂ) : ∃ ε : (Ô ℚ)ˣ, ∀ t, ∃ c, algebraMap O ℂ c =
  ψf E t ∧ φ c = ψf E (t * finAdeleIncl ℚ E ε) := by
  choose! ζ J using fun (z : ℂ) h ↦ isIntegral_iff (R := O).1
    ((IsPrimitiveRoot.orderOf z).isIntegral (orderOf_pos_iff.2 h)).tower_top
  refine .elim ((isCompact_Ô.prod isCompact_Ô).inter_iInter_nonempty (fun t ↦ {p | φ (ζ (ψf E t)) =
    ψf _ (t * finAdeleIncl _ _ p.1) ∧ (ψf E (t * finAdeleIncl _ _ (p.1 * p.2))).1 = ψf _ t})
    (fun _ ↦ by apply_rules [IsClosed.and, isClosed_eq, Continuous.subtype_val] <;> fun_prop)
    fun U ↦ ?_) fun _ ⟨⟨a, c⟩, H⟩ ↦ ⟨.mkOfMulEqOne ⟨_, a⟩ ⟨_, c⟩ (Subtype.ext (adeleMap_injective
    (algebraMap _ E) (eq_of_ψf (by aesop)))), (⟨_, J _ <| isOfFinOrder_ψf ·, by aesop⟩)⟩
  choose N hN _ using exists_forall_mul_mem_Ô (U.restrict id)
  obtain ⟨P, _, I⟩ := isPrimitiveRoot_exp N hN, NeZero.mk hN, IsFractionRing.injective O ℂ
  have Q := (J _ (P.isOfFinOrder hN) ▸ P).of_map_of_injective I
  have P' := isRoot_cyclotomic_iff.1 (map_cyclotomic _ φ ▸ (Q.isRoot_cyclotomic hN.pos).map)
  obtain ⟨⟨k, _⟩, l, _⟩ := P.eq_pow_of_pow_eq_one P'.1, P'.eq_pow_of_pow_eq_one P.1
  refine ⟨(k, l), by simp, mem_biInter fun t _ ↦ (Q.eq_pow_of_pow_eq_one (ξ := ζ (ψf E t)) (I
    (by simp_all [isOfFinOrder_ψf, ← Circle.coe_pow, ← map_nsmul_eq_pow, ψf_of_mem]))).elim ?_⟩
  simp [-nsmul_eq_mul, ← nsmul_eq_mul', map_nsmul_eq_pow]
  grind [isOfFinOrder_ψf, P.isOfFinOrder, pow_right_comm]

/-- The full structure of a model: the class of g⁻¹a in (𝔸_f / Ô)ⁿ, for a in Eⁿ, is sent to the
torsion section π(a). -/
noncomputable def fullStructure :
  y.FullStructure := have K := by simpa [← m.lattice_eq] using @Y.sub_mem_periodLattice_iff
  by refine ⟨⟨⟨(m.uniformisation.expMap <| Y.periodPoint <| ratLift g ·), ?_⟩, ?_⟩, fun _ ↦ ?_,
    m.level_eq, fun ι ↦ Y.isFrameFor.elim fun a F ↦ (exists_unit_on_roots_of_unity ι).imp' (a * ·)
    fun ε H k s t _ _ ↦ (H _).imp fun _ h ↦ ⟨by simpa [mul_right_comm]
    using h.2, fun _ _ ↦ (lift_commutator_iff_weil_pairing _ m.hasThetaCoords · · |>.2 (by
    simpa [*, mul_add, map_add_eq_mul, (ψf_unit_eq_one _).2, (D.mem_T _).1,
      Y.riemannForm_eq, -nsmul_eq_mul, ← frameTorsionClass_apply, show ∀ ξ a b,
      xiForm ξ (frameCoords g a) (k • b) = k * xiForm ξ s t + xiForm ξ (k • s) (b - t) +
    xiForm ξ (frameCoords g a - s) (k • b) by simp [star_trivial, xiForm, -nsmul_eq_mul]; grind,
      Circle.ext_iff] using (fourierChar_polarisationForm F (ratLift g (torsionClass s))
      (k • ratLift g (torsionClass t))).symm))⟩⟩ <;>
    simp [← equivariant, ← toRealVectors_smul, K, ← map_add, map_add (frameTorsionClass g)]

variable {V : _} {V'} [FinComplexSpace V] [FinComplexSpace V'] {D : PEL E} {g : _} {g'} {ℓ :
  _} {ℓ'} {Z τ : _} {X : ThetaFamily D Z τ} {O : _} [CommRing O] [ValuativeArc O] {x x' :
  ThetaObject X (Spec ⟨O⟩)} {Y : PeriodMap D g ℓ V} {Y' : PeriodMap D g' ℓ' V'}
  (z : GL D.Index E) (hz : ratConj z ℓ = ℓ') (m : x.TorusModel Y) (m' : x'.TorusModel Y')

attribute [local simp] PeriodMap.intAction riemannForm_pullForm polarisationForm star_mulVec
  dotProduct_mulVec π ext_iff₂

include hz

end ThetaObject.TorusModel

/-- A family of theta tori with fixed frame g over a domain U in ℂ^(n−1): periods analytic, with
differential injective modulo ℂ-linear maps; β and B(Q·, ·) constant; Re B positive
definite. -/
structure AnalyticFamily (D : PEL E) where
  U : TopologicalSpace.Opens (BallBase D.Index)
  isConnected : _root_.IsConnected U.1
  (frame) reflection : _ → _
  torus b : ThetaTorus D frame (reflection b) (BallFibre E D.Index)
  analyticAt : ∀ b₀ ∈ U, ∀ w, AnalyticAt ℂ (torus · |>.Q w) b₀
  eq_zero_of_linear : ∀ b ∈ U, ∀ v, let d y := fderiv ℂ (torus · |>.Q ((torus b).Q.symm y)) b v
    (∀ y, d (Complex.I • y) = Complex.I • d y) → v = 0
  form_const b' b : (torus b).β = (torus b').β ∧ ∀ w, (torus b).B ((torus b).Q w) =
    (torus b').B ((torus b').Q w)
  re_pos b : ∀ u ≠ 0, 0 < ((torus b).B u u).re


