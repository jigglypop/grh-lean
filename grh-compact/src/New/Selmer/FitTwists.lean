import New.Heights.Heights
import Lib.LocalGL.TraceFormula.ChangingSigns
import New.Exchange.AlgebraicPartDefs

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

This file: Adjoint of the Hecke polynomial operator in each Galois-conjugate Petersson product.
Projecting tested forms to lifts does not increase any conjugate norm. Hecke algebra off the level,
eigenspaces and their projections on the proof's spaces. Auxiliary theta descent as a map of forms,
its equivariance and adjoint. Spaces of lifts, ramified and rank-one pairs, budget; what a good
twist family satisfies. -/
seal Finset.univ Finset.sum Finset.prod

open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n) {w} (hw : _ ≠ w) (hS :
  w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) {e₀' :
  MonoidAlgebra ℂ (O.ChosenGL r)} {Z' : Submodule ℂ O.FormV}

/-- The operator by which e₀, in the group algebra of ∏_{w ∈ M} GL_r(k_w), acts on forms on V
through the representation `AuxPair.formAction`. -/
noncomputable abbrev AuxPair.groupAlgAction := O.formAction.asAlgebraHom e₀

/-- y is orthogonal to Z ∩ im e₀ ∩ ker H_w(X), X = `AuxPair.testValue` w, for every split place w
off the chosen places, the places of the twist and their conjugates. -/
def AuxPair.IsTested y := ∀ w hw hS,
  y ∈ ((O.groupAlgAction e₀).range ⊓ (O.heckePolyOnForms (w := w) hw hS (O.testValue w)).ker ⊓ Z)ᗮ

/-- Ξ is integral at every embedding ℂ → ℂ_l and tested (`AuxPair.IsTested`) by Y, the image of the
idempotent with label X − 1 at each place of M, and Z = ker θ. -/
def AuxPair.IsTestForm l [Fact (Nat.Prime l)] Ξ := (∀ j : PadicPlace l, Ξ ∈ integralForms j) ∧
  O.IsTested (tupleIdem r fun _ ↦ .X - 1) O.θ.ker Ξ

/-- ‖ι det⟨pr_Z y_a, pr_Z y'_b⟩‖ ≤ exp(rβ dim Z), r = rank W, for all families of dim Z forms
with y_a integral at every embedding ℂ → ℂ_ℓ, y'_b integral at ι and satisfying `AuxPair.IsTested`
for e₀ and Z^⊥. -/
def DenominatorLe β := ∀ d, finrank ℂ Z = d → ∀ y y' : Fin d → _,
  (∀ a (j : PadicPlace ℓ), y a ∈ integralForms j) →
  (∀ b, y' b ∈ integralForms ⟨(algebraMap _ ℂ_[ℓ]).comp ι.toRingHom⟩ ∧ O.IsTested e₀ Zᗮ (y' b)) → ‖ι
  (of fun a b ↦ inner ℂ (y a) (Z.starProjection (y' b))).det‖ ≤ .exp (d * (Fintype.card r * β))

section

omit [WeilData E]

end

variable {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) {p y} {w : _}

/-- w is a split place (w̄ ≠ w), and neither w nor w̄ is one of the chosen places over g. -/
def Data.IsSplitOffLevel w := w.IsSplit ∧ w ∉ (Set.range D.chosen).conjClosure

/-- The Hecke algebra away from g: the families of operators on level g forms of all spaces V
given by one element of the group algebra of the elements of G_f trivial at the chosen
places. -/
def Data.heckeAlgebra : Subalgebra ℂ (∀ {s} (V : Space _ _ s), End ℂ (D.principalForms V)) where
  carrier := {p | ∃ a, ∀ s V y, asAlgebraHom
    ((V.formRep _).comp (trivialOn _ (.range D.chosen)).subtype) a y.1 = @p s V y}
  mul_mem' | ⟨a, _⟩, ⟨b, _⟩ => ⟨a * b, by simp [*]⟩
  add_mem' | ⟨a, _⟩, ⟨b, _⟩ => ⟨a + b, by simp [*]⟩
  algebraMap_mem' := (⟨· • 1, by simp⟩)

/-- For x = (w, j), the element of `Data.heckeAlgebra` acting on level g forms of every V by
T_{w,j}, if w ≠ w̄ and neither is a chosen place; otherwise 0. -/
noncomputable def Data.heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra := if h :
  D.IsSplitOffLevel x.1 then ⟨fun _ ↦ .restrict _ fun _ m ↦ heckeSplit_mem_levelSpace h.1 x.2
  (levelSpace_anti (maxCompactAt_le_levelOf h.2) m) levelOf_le_Kf m, heckeGL ((leftRegular ℂ
  _).comp ((atSplit h.1).codRestrict _ (by grind [mem_trivialOn, atPlace_atSplit_of_ne, star_star,
  IsSplitOffLevel])))
  x.2 1, by simp [heckeSplit, heckeGL, heckeFun_sum, MonoidAlgebra.one_def]⟩ else 0

/-- The p-part: forms on V of principal level g on which each Hecke element `Data.heckeOperator` x
acts by the scalar p(x). -/
noncomputable def Data.eigenPart (p : _ → ℂ) := ⨅ x, ((D.heckeOperator x).1 V).eigenspace (p x)

/-- The primitive labels c of degree the rank of V whose idempotent e_c, acting at the place x
over g, does not kill the p-part of V. -/
def Data.occurringLabels p x := {c | IsPrimitiveLabel (Fintype.card D.RowIndex) c ∧ ∃ y ∈
  D.eigenPart V p, asAlgebraHom ((D.principalRep V).comp (.mulSingle _ x)) (labelIdem _ c) y ≠ 0}

variable [Module.Finite ℂ (D.principalForms V)]

open Set MulChar Space Kf AuxPair
variable {E r n : _} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] (O :
  AuxPair E r n) {P : _} (D : Data P) (ϑ : D.TameChar) (j)

/-- If k stabilises the standard lattice of W and has reduction s at the chosen places above g,
then (θΞ)(gk) = θ(sΞ)(g) for every form Ξ on V and every adelic g. -/
lemma AuxPair.theta_mul_eq_theta_formAction k {s} (hk : reduceFamily _ k = s) Ξ g :
  O.θ Ξ (g * (1, k.1)) = O.θ (O.formAction s Ξ) g := by
  simp [← hk, theta_eq_smul_star_lift_swap]; left
  erw [O.pairThetaKernel.swap.lift_equivariant (isAutomorphic_algFormCoeff Ξ.1).conj, map_smul,
    pairWeil_integrated_fin O.W, O.pairWeil_upsilon k _ 1 (reduceFamily_liftResidue _)]
  simp [Space.lift, ← algFormCoeff_algFormRep, ← Finset.prod_inv_distrib, ← inv_apply_eq_inv',
    ← star_apply']
  ac_rfl

/-- For each j there is a ℂ-linear map from the forms on V_j to the forms of principal level g
on W_j which, when 1 ≤ j ≤ m, sends Ξ to the auxiliary theta lift θ_jΞ. -/
lemma Data.exists_theta_to_principalForms : ∃ L : _ →ₗ[ℂ] D.principalForms (D.spaceW j),
  j ∈ D.LiftIndex → ∀ Ξ, (L Ξ).1.1 = (D.auxPair ϑ j).θ Ξ := by_cases (fun h ↦ ⟨.codRestrict _
  ((AuxPair.θ _).codRestrict _ (theta_eq_smul_star_lift_swap _ · ▸ SMulMemClass.smul_mem _
  (by simpa using! (((D.fitsParams_auxPair ϑ ⟨j, h⟩).isEdge.isArrow _ _ (auxDatum _).2).2 ⟨_,
  (isForm_ofAlgForm (isHCParam_paramV _) _).conj⟩).2.conj))) fun Ξ ↦ mem_levelSpace_formRep_iff.2
  fun | _, ⟨k, _, rfl⟩ => by simpa using!
  theta_mul_eq_theta_formAction (s := 1) _ k ‹_› Ξ, by tauto⟩) (by simp [·])

/-- The map θ_j^* from forms of parameter ς and principal level g on W_j to algebraic forms on V_j,
adjoint to a map θ_j given by `exists_theta_to_principalForms`; 2ς = `Data.paramW`. -/
noncomputable def Data.auxLift : D.principalForms (D.spaceW j) →ₗ[ℂ] (D.auxPair ϑ j).FormV :=
  (exists_theta_to_principalForms ..).choose.adjoint

/-- An index set for U(2z): blocks of 12, 4, 4 and 2z − 20 indices, so of 2z elements when z ≥
10. -/
abbrev Data.RankOneIndex z := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)

variable {P : _} (D : Data P)

/-- The map θ_j^* for the twist ϑ (`Data.auxLift`), restricted to the good forms of parameter ς
and principal level g on W_j, with values in forms on V_j. -/
noncomputable abbrev Data.goodLift ϑ j := D.auxLift ϑ j ∘ₗ (D.goodForms _).subtype

/-- The pair p = (ν, z) is ramified: the tame part of ν is non-trivial exactly
at the chosen places. -/
def Data.Pair.IsRamified {D} (p : @Pair P D) := ∀ w, p.ψ w ≠ 1 ↔ D.IsChosen w

/-- The pair p = (ν, z) is of rank one for j: m < z ≤ r, 1 ≤ j ≤ m, ν has tame part ω^j, and w_j
+ r − t ≤ c ≤ w_j, where −c is the weight of ν and w_j = `Data.w` j. -/
def Data.Pair.IsRankOne {D} (p : @Pair P D) j := p.HasLiftRank (RankOneIndex p.z) ∧
  p.z ∈ Set.Ioc D.m D.r ∧
  (j ∈ D.LiftIndex ∧ p.ψ = D.ω ^ (j : ℤ)) ∧ ∀ v, p.c v ≤ D.w j v ∧ D.w j v + D.r ≤ p.c v + D.t

/-- The budget for congruences B₀ = f·a·(log b)³/(mk), a = `Data.a`. -/
noncomputable abbrev Data.B₀ := D.budget / (D.m * D.k)

/-- Q_ι is prime to ℓ, and for 1 ≤ j ≤ m, at the twists ϑ_ι^j: 𝒵_j and the rank-one lines ℂΞ_p
of index j have denominators ≤ rγ_ℓ, γ_ℓ with ∑γ_ℓ ≤ B₀; inverse ratios of ramified pairs
have height ≤ x⁹⁹⁹. Here 𝒵_j is the image of `Data.goodLift`, Ξ_p = `LValueData.trivialLift`,
denominators are as in `DenominatorLe`, and ratios as in `Data.Pair.ratio`. -/
structure Data.IsFitFamily (θ : PrimePadicIso → D.MFoldTwist) where
  coprime ι : Nat.Coprime ι.1.1 (θ ι).levelNorm
  denominator_le j : ∃ γ, (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ D.B₀) ∧ ∀ ι, DenominatorLe
    ι.2 _ D.e₀ (D.goodLift ((θ ι).powTwist j) j).range (γ ι.1) ∧ ∀ p : D.Pair, ∀ H : p.IsRankOne j,
    DenominatorLe ι.2 _ (tupleIdem _ fun _ ↦
    .X - 1) (ℂ ∙ (p.lValueData H.1 ((θ ι).powTwist j)).trivialLift) (γ ι.1)
  height_le j (p : D.Pair) s : p.IsRamified → HeightLe (D.x ^ 999) fun ι ↦
    (p.ratio ((θ ι).powTwist j) s)⁻¹
