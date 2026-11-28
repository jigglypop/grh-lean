import Lib.Shimura.IntegralModel.NeatLevel
import Lib.LocalGL.Green.LabelIdempotents
import Lib.CM.FormalGroup.FormalHeight
import Lib.Weil.Periods.BesselIntegral
import Lib.SiegelWeil.RallisInner.SharpData
import Lib.SiegelWeil.Mass.MassRatio

/-! Known result: Theta lift for a definite unitary pair as a class sum on algebraic modular forms.
The pair here is U(n)×U(n′) over a CM field with n < n′. The kernel is the matrix of Taylor
coefficients of the theta function against Schur polynomials, and the constant is left unspecified.
Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999); Kashiwara–Vergne 1978; R.
Howe, Transcending classical invariant theory, JAMS 2 (1989).

Known result: Seesaw identity for periods of theta lifts. The form here is for any two unitary pairs
whose kernels agree up to moderate factors for a spanning set of Fock polynomials. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, so are
those of the descent. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic forms of several
variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

Known result: Non-vanishing of theta lifts in large rank. The form here is for unitary groups with
target rank more than twice the source rank and for finite data sharp at a level, and it uses no
L-functions. If the lift vanishes, the real matrix coefficient of the datum convolves the form to
zero. Source: S. Rallis, Injectivity properties of liftings associated to Weil representations,
Compositio 52 (1984); J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic
quotients, Crelle 428 (1992).

This file: Definite theta lift equals class-sum lift of algebraic forms; matching of parameters.
Seesaw: periods of a descent are read on periods of a lift. Rallis inner product formula for sharp
data; injectivity of the lift in Weil's range. -/
seal Finset.univ Finset.sum Finset.prod

open Set Fintype Matrix MeasureTheory NumberField Space Submodule

variable {E n n' : Type} [Field E]

variable {E n m n' m' : Type} [Field E] [CMType E] [Fintype n] [Fintype m] [Fintype n']
  [Fintype m'] {s t s' t'} {S : Space E n s} {T : Space E m t} {S' : Space E n' s'}
  {T' : Space E m' t'}

lemma Space.height_reindex e he g : (S.reindex e he).height (.reindex (t := t) e he g) =
  S.height g := by simp [height, firstMinimum, image, reindex_equiv (e.piCongrLeft' _).symm,
  baseLattice, archCoords, ↓move_vecAtPoint, vecAtPoint, reindex,
  ← map_inv, PiLp.norm_eq_of_L2, sum_prod_type, mulVec_eq_sum, reindex_equiv e, funext_iff]

lemma Space.integrable_moderate_mul_forms {k d e r} (h : IsConjKernelPair k) (w :
  S.ModerateWeight T) (f : S.Form (k d)) (y : T.Form e) : Integrable (fun z ↦ w.weightFn z * f z * y
  (w.groupMap z * r)) S.quotMeasure := y.2.isBoundedMeasurable.integrable_mul_comp
  (((h.form_mem_rapidFunctions f).2.mul w.3).integrable (w.weightFn.2.mul f.2.continuous)) _

/-- The bilinear form (f, y) ↦ ∫ M(z) f(z) y(j(z)r) dz over [U(S)], for forms f on S, y on T,
continuous moderate M, continuous j and a real point r. -/
noncomputable def Space.periodPairing {k d e} (h : IsConjKernelPair k) (w : S.ModerateWeight T) (r :
  GInf E t) : S.Form (k d) →ₗ[ℂ] T.Form
  e →ₗ[ℂ] ℂ := by apply LinearMap.mk₂ ℂ (∫ z, w.weightFn z * · z * · (w.groupMap z *
  (r, 1)) ∂S.quotMeasure) <;> simp_intro .. [integrable_moderate_mul_forms h w, ← integral_add,
  ← integral_const_mul, ← mul_add, ← add_mul] <;> congr! 2 <;> erw [coe_smul] <;> simp [field]

attribute [local simp] measureReal_univ_ne_zero indicator partialIntegral mem_localLevel

variable [WeilData E]

variable {a b S₀ J c} {T : Space E m t} {F γ' ψ y} (hF : IsSharp b S₀ F J c) [hb : b.HasWeight γ' ψ]
  (v : PairFock E s t) (hJ : HasLevel y J) (hy : y ∈ S.rapidFunctions) (hM : 2 * card n < card m)
  (h0 : lift (pairThetaKer S T a b) (((S.hom T).integrated v) F) y = 0)

include ψ hF hJ in
/-- For F sharp of mass c, y right J-invariant, φ = v ⊗ F, u finite: c ≠ 0, and ∫⟨φ, ω(g)φ⟩⟨y',
R(ug)y⟩ over g integral off S₀ equals c∫⟨v, Ω(x)v⟩⟨y', R(xu)y⟩dx over real points x, with Ω
= `realPairWeil` γ γ'. -/
lemma IsSharp.partialIntegral_eq γ y' u : c ≠ 0 ∧ partialIntegral S₀ᶜ (weilMatrixCoeff b
  (integrated _ v F) * fun g ↦ S.petersson y' (rightRegular ℂ _ ℂ ((1, u) * g) y)) = c * ∫ x,
  realInner v (realPairWeil γ γ' (x, 1) v) * S.petersson y' (y <| · * (x, 1) * (1, u)) := by
  have o := J.isOpen_of_one_mem_interior ⟨_, ⟨isOpen_Kf.inter isOpen_ne.preimage_of_continuous,
    fun g k ↦ (ite_ne_right_iff.1 (mt (hF.coeffIntegrand_eq g (Kf_le_localLevel k.1)).trans
    k.2)).1.1⟩, by simp [weilMatrixCoeff, hF.self_ne_zero]⟩
  use by simp [← hF.mass_eq, hF.self_ne_zero, isCompact_Kf.relIndex_ne_zero o]
  rw [mul_comm c, ← (integral_indicator_const (μ := volume) (dataInner _ F F) (o.inter isOpen_Kf
    ).measurableSet).trans (hF.mass_eq.subst (by simp [measure_inter_eq_inv_relIndex isCompact_Kf o,
    Measure.real, field])), ← integral_prod_mul, partialIntegral,
    ← integral_indicator (isOpen_localLevel _).measurableSet]
  congr!
  rw [indicator, Pi.mul_apply, weilMatrixCoeff, pairWeil_integrated_all, dataInner_integrated,
    ← pairWeil_integrated_fin]
  simp_all [hF.mem_finitePart, hF.coeffIntegrand_eq, petersson, Prod.mul_def, ← mul_assoc,
    realPairWeil, mem_Kf_iff]
  grind

include ψ hF hJ hy hM h0 in
/-- Let S, T have ranks n, m with 2n < m, φ = v ⊗ F with F sharp for J, and y, y' automorphic
and rapidly decreasing, y fixed by J with zero lift by φ. With Ω = `realPairWeil` γ γ',
∫⟨v, Ω(x)v⟩⟨y', R(x)y⟩ dx =
0, x over real points.

Known result: Non-vanishing of theta lifts in large rank. -/
lemma integral_eq_zero_of_lift_eq_zero γ {y'} (hy' : y' ∈ S.rapidFunctions) : ∫ x,
  realInner v (realPairWeil γ γ' (x, 1) v) * S.petersson y' (y <| · * (x, 1)) = 0 := have P :=
    (inner_product_formula hM a b (hF.clean v) hy hy' ·)
  by simpa [by simpa using hF.partialIntegral_eq v hJ γ y' 1] using (tendsto_partialIntegral S₀
          (P (integrated _ v F)).1).congr (f₂ :=
    fun _ ↦ 0) (exists_dual_datum b hM (hF.vacuum_off _ v disjoint_sdiff_right)
    ·.finite_toSet.sdiff |>.elim fun f' _ ↦ by simpa [petersson, *, ↓← (integral_indicator
    (isOpen_localLevel _).measurableSet)] using (P f').2)

/-- Rallis inner product formula, rk T > 2 rk S, v an edge from type e: there is A ≠ 0 such
that, for F sharp for J of mass c, the lift L by v ⊗ F kills no nonzero J-invariant form y,
and ⟨Ly', Ly⟩ = Ac∑ρ(γ)⟨y', R(γ)y⟩ over cosets off S₀ (`cosetTerm`).

Known result: Rallis inner product formula by doubling. -/
lemma rallis_inner_product_euler {γ v e e'} (K : IsEdge (realPairWeil γ γ') e e' v) (hM : 2 * card
  n < card m) : ∃ A ≠ 0, ∀ (a b : AutChar E) {ψ ψ' S₀ J F c} [a.HasWeight γ ψ] [b.HasWeight γ' ψ'],
  IsSharp b S₀ F J c → ∀ y : S.Form e, HasLevel y
  J → let L := formLift (pairThetaKer S T a b) e e' (integrated _ v F); (L y = 0 → y = 0) ∧ ∀ y',
    HasSum (A * c * cosetTerm (card m) b S₀ᶜ y' y ·) (T.petersson (L y') (L y)) :=
  ⟨T.quotMeasure.real univ * _, by simpa using K.inner_ne_zero, fun a b ↦
  fun hF y hJ ↦ have A := (K.isArrow a b hF.mem_finitePart).1
  by simp [A.coe_formLift]; use fun e ↦ by
       simpa [y.2.petersson_real_translate K.isCuspKernel_source y.2, ← mul_assoc, K.inner_ne_zero,
                            ← inner_eq_petersson] using (integral_eq_zero_of_lift_eq_zero hF v hJ
         (A y).1 hM (A.coe_formLift y ▸ congr($e.1)) γ (A y).1), fun y' ↦ (inner_product_formula hM
    _ _ (hF.clean v) (A y).1 (A y').1).rec fun I e ↦ e ▸ .congr_fun (.mul_left _ (by
    simpa [↓hF.partialIntegral_eq v hJ γ, y'.2.petersson_real_translate K.isCuspKernel_source
      (y.2.comp_mul_right _), ← mul_assoc] using hasSum_partialIntegral_coset ∅ cosetRep
      (hF.vacuum_off _ v disjoint_compl_right) I nofun (left_eq_inf.2 nofun) ((existsUnique_congr
      (by simp +contextual [cosetRep, Quotient.eq_mk_iff_out, QuotientGroup.leftRel_apply])).1 <|
      @existsUnique_eq _ ⟦·⟧))) fun _ ↦ by rw [cosetTerm]; ring!⟩
