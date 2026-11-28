import Lib.General.Geometry.Lefschetz
import Lib.Shimura.ThetaGroup.RigidFibres
import Lib.Shimura.Uniformisation.BallModel

/-! Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
(known result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise step
(known result; see Lib.Shimura.CongruenceRelation.CongruenceStep).

This file: Deep principal levels for finitely many isogenies; finite torsion index sets. Hecke
isogenies at a split place: multiplier, action on level points, kernel in w-torsion. Kuga–Sato fibre
powers, their complex points up to isomorphism, and level covers as closures. -/

noncomputable section

open NumberField Subgroup Submodule nonZeroDivisors
variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {𝔑 : 𝓞 E} (𝔪 : (𝓞 E)⁰)

@[simp] lemma levelGU_inf_one : levelGU n 𝔑 ⊓ levelGU n 1 = levelGU n 𝔑 := inf_of_le_left fun _ h ↦
  mem_levelGU_of_local h.1 h.2.1 (·.2.one_notMem.elim)

/-- For a non-zero element 𝔪 of O_E, the set of non-zero elements of (𝔸_f / Ô)ⁿ ≅ (E / O_E)ⁿ
killed by 𝔪. -/
abbrev NonzeroTorsion n := {s : torsionBy _ (AdelicTorsion E n) 𝔪.1 // s ≠ 0}

instance finite_torsionBy :
  Finite (torsionBy _ (AdelicTorsion E n) 𝔪.1) := Nat.finite_of_card_ne_zero
  (by rw [← torsionBySet_span_singleton_eq, card_torsionBySet_adelicTorsion] <;> simp)

instance : ((levelGU n 𝔪).subgroupOf (levelGU n 𝔑)).FiniteIndex := ⟨relIndex_inf_ne_zero (by
  simp [relIndex_eq_one.2, levelGU]) ((isCompact_intGL isCompact_Ô).relIndex_ne_zero
  (isOpen_congruenceGL_span (by simp)) ∘ relIndex_eq_zero_of_le_right fun _ ↦ (·.2.1))⟩

open Matrix IsDedekindDomain HeightOneSpectrum Nat Set QuadField GeneralLinearGroup

attribute [-simp] coe_units_inv MonoidHom.coe_comp

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n]

end

variable {E n : Type} [Field E] [CMBase E] [Fintype n] {D : PEL E} {d₀ : ℕ} [HasQuadSubfield d₀ E]
  {v : n → 𝔸f E} {w : SplitFinPlace E} {C : Submodule (ResField w.1) (n → ResField w.1)}

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory ThetaFamily
  ThetaObject Obj Over Fintype TorusModel ValuativeArc ModuliPoint Fint Function
variable {E : Type} [Field E] [CMBase E] (D : PEL E)
  (R : Subalgebra (𝓞 E) E) {κ} {ν : ℕ} [Finite κ] {T : AlgebraicGeometry.Scheme}
  {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {O : Type} [CommRing O] [ValuativeArc O]

/-- A universal family for D over a Dedekind ring R ⊂ E: projective smooth base of relative
dimension |n| − 1, with complex objects modelling all analytic families holomorphically,
dense in the base. -/
structure UniversalFamily where
  isDedekindDomain : IsDedekindDomain R
  base : Over (Spec ⟨R⟩)
  family : ThetaFamily D _ (base.hom ≫ specMap (algebraMap ..))
  hasProjEmbedding : HasProjEmbedding base.hom
  smooth : SmoothOfRelativeDimension (card D.Index - 1) base.hom
  obj : AnalyticFamily D × _ → (specOver R ℂ ⟶ base)
  model a : TorusModel (X := family) (obj a).left (a.1.torus a.2).toPeriodMap
  holomorphic f : ∀ b ∈ f.U, ∀ z, HolomorphicAt (fun q ↦
    atGeneric (model (f, q.1)).uniformisation.expMap q.2 ≫ (toFamily (obj _).left).left) (b, z)
  dense : IsDenseFamily (obj · |>.left)

attribute [instance] UniversalFamily.hasProjEmbedding

variable {D R} {U : UniversalFamily D R} (𝔪 : (𝓞 E)⁰) (y : ThetaObject X T) (Q : κ →
  (𝟙_ _ ⟶ y.groupScheme))

instance {S : Scheme} {F : Discrete κ ⥤ Over S} : HasLimit F := inferInstance

/-- For a family X and a finite index type κ, the fibre power over the base of X of κ copies of
its abelian scheme. -/
abbrev ThetaFamily.fibrePower κ [Finite.{1} κ] := ∏ᶜ fun _ : κ ↦ X.A

/-- The i-th projection from the fibre power `ThetaFamily.fibrePower` of the family X to its abelian
scheme, as a morphism of the underlying schemes. -/
abbrev ThetaFamily.proj i := (Pi.π _ i : X.fibrePower κ ⟶ _).left

/-- The T-point of the fibre power `ThetaFamily.fibrePower` lying over the object y whose i-th
component is the section Q_i of the abelian scheme of y. -/
def ThetaObject.pointOf : T ⟶ (X.fibrePower κ).left :=
  (Pi.lift (y.isGroupBaseChange.pointEquiv <| Q ·)).left

variable {y Q} (a : ModuliPoint E D.Index ν) (t :
  Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left)

/-- t is `ThetaObject.pointOf` of an object modelled on the frame and line of a, with sections the
images of the non-zero 𝔪-torsion classes and of the P_i under the model. -/
@[mk_iff] inductive ThetaFamily.IsPointOf : Prop | mk {x V} [FinComplexSpace V] {Y :
  PeriodMap D a.x a.reflection V} (m : TorusModel x Y)
  (h : t = x.pointOf ((m.fullStructure.torsionPoint ·.1) ⊕ᵥ (m.π <| a.P ·)))

@[reassoc (attr := simp)] lemma ThetaObject.pointOf_hom : y.pointOf Q ≫ hom _ =
  y := by simp [pointOf]

@[reassoc (attr := simp)] lemma ThetaObject.pointOf_proj i : y.pointOf Q ≫ proj i =
  (Q i).left ≫ y.toFamily.left := congrArg Hom.left (Pi.lift_comp_π ..)

/-- For a = (x, ℓ, P), a chosen complex point over R of the fibre power of the family: an object
modelled on (x, ℓ), with its non-zero 𝔪-torsion points and the points P. -/
def UniversalFamily.datumPoint := ((exists_ball_family a).elim fun f h ↦ h.2.1 ▸ ⟨homMk _, U.model
  (f, 0), rfl⟩ : ∃ t : specOver R ℂ ⟶ (Over.map U.base.hom) _, U.family.IsPointOf 𝔪 a t.1).choose

lemma fibrePower_ext_iff {t t' : T ⟶ _} : t = t' ↔ t ≫ (X.fibrePower κ).hom = t' ≫ hom _ ∧ ∀ i, t ≫
  proj i = t' ≫ proj i := ⟨by lia, (congr($(show homMk (U := .mk _) t ·.1 = homMk t' by aesop).1))⟩

variable {𝔪} {a} {b : ModuliPoint E D.Index ν} {t} {J : Type} [Finite J]
  (γ : J → (𝓞 E)⁰ × GUPlus E D.Index) {s u : Spec ⟨ℂ⟩ ⟶ _}

attribute [local simp] act isLevelIso_iff fibrePower_ext_iff

/-- Let s, u be complex points of a fibre power of the family X, attached (`ThetaFamily.IsPointOf`)
to a and b with their 𝔪-torsion. Then s = u iff some z is an isomorphism from a to b
(`ModuliPoint.IsLevelIso`) at level K(𝔑) ∩ K(𝔪). -/
lemma ThetaFamily.IsPointOf.eq_iff (h : X.IsPointOf 𝔪 a s) (k : IsPointOf 𝔪 b u) :
    s = u ↔ ∃ z, a.IsLevelIso (levelGU _ D.𝔑 ⊓ levelGU _ 𝔪) z b := by
  obtain ⟨⟨m, rfl⟩, m', rfl⟩ := h, k
  have J :=
    (Over.forget _).map_injective.comp ((isGroupBaseChange ‹_›).pointEquiv (T := 𝟙_ _)).injective
  simp [show ∀ w, w ∈ frameLattice b.x ↔ ‹PeriodMap ..›.Q w ∈ m'.uniformisation.L by
    simp [m'.lattice_eq, mem_classLattice, frameLattice], ← π.eq_1]
  use fun ⟨rfl, s, P⟩ ↦ ?_, fun ⟨z, ⟨h, k⟩, hz, P⟩ ↦ (m.exists_isogeny z hz m' rfl h.2.1.isIntMatrix
    (levelGU.isScalarFrame_inv_one h)).elim fun ρ ⟨ψ, _, _, c, v, p⟩ ↦ by
    suffices T : ∀ {𝔞}, _ ∈ levelGU D.Index 𝔞 → ∀ s ∈ torsionBy _ _ 𝔞,
      m.fullStructure.torsionPoint s ≫ ψ = m'.fullStructure.torsionPoint s from ((m.isRigid_pullback
      (.id _) (by simp [specMap])).eq_of_hom (Category.id_comp _) ρ.symm ψ (by simp [← pairing_comp,
      c]) (by rw [FullStructure.eta_eq, FullStructure.eta_eq, T h _ ·.2])).imp_right
      (by simp_all [← ·, ← comp_left_assoc, T k])
    rintro 𝔞 k ⟨y⟩ a; choose M m e using (mem_span_singleton_iff_exists_mul.1 <| k.2.2 · ·)
    erw [v, eq_add_of_sub_eq (Matrix.ext e : _ = 𝔞 • M), add_mulVec, smul_mulVec, ← mulVec_smul,
      map_add, torsionClass_mulVec_eq_zero m a]; aesop
  choose z hF hQ hz using m.exists_matrix_of_hom m' (𝟙 _) (hψ := ⟨by simp⟩) one_ne_zero (by simp)
  have T := m.torsionPoint_comp _ hF
  set k := _ * a.x
  simp at T
  have I {k} (h : ∀ {y}, _ = 0 → torsionClass (k *ᵥ y) = 0) (i j : D.Index) : k i j ∈ Ô E :=
    mul_one k ▸ torsionClass_eq_zero.1 (h (torsionClass_eq_zero.2 ((Ô E).matrix.one_mem · j))) i
  have K {𝔞} h (s : ∀ {y}, 𝔞 • y = 0 → m.fullStructure.torsionPoint y = _) : k ∈ levelGU _ 𝔞 :=
    ⟨⟨1, by
    simp [k, ↓← ‹PeriodMap ..›.isFrameFor.mul_iff, mul_assoc, ← IsFrameFor.conj_iff]
    convert ← ‹PeriodMap _ a.x ..›.isFrameFor
    ext; exact sub_eq_zero.1 ((traceForm_nondegenerate ℚ E).1 _ fun a ↦ by
      simpa [show D.ξ ≠ 0 from (by simpa [·] using D.xi_im_pos_and_re_eq_zero v₀), mul_assoc,
        mul_comm a] using hQ (toRealVectors (Pi.single _ a)) (toRealVectors (Pi.single _
        (star D.ξ⁻¹))))⟩, mem_intGL.2 ⟨I (m'.fullStructure.injective <| by simp [← T, ·]),
    I (m.fullStructure.injective <| by simp [T, ·])⟩, fun i j ↦
    mem_span_singleton_iff_exists_mul.2 ⟨_, torsionClass_eq_iff.1 (m'.fullStructure.injective
    (T (Pi.single j (isUnit_algebraMap_finAdele (a := 𝔞) h).unit⁻¹.1) ▸ s (torsionClass_eq_zero.2
    (by simp [ite_mem, Algebra.smul_def])))) i, by simp [mul_sub, mul_left_comm]⟩⟩
  use z, ⟨K D.level_ne_zero (m.fullStructure.eta_eq ⟨_, ·⟩ ▸ m'.fullStructure.eta_eq _),
    K (by simp) (dite _ (by simp [·]) <| (J ·) ∘ s _ ·)⟩, hz, (J <| hF _ ▸ P ·)

namespace UniversalFamily

/-- For a finite family γ of pairs (𝔪_j, g_j), the reduced closure, in a product of fibre
powers, of the tuples of complex points of a·(g_j, 1) with their 𝔪_j-torsion. -/
abbrev GraphClosure ν := ReducedClosure fun j a ↦ U.datumPoint (ν := ν) (γ j).1 (.act a (γ j).2)

variable {γ} (C : U.GraphClosure γ ν)

lemma isPointOf_datumPoint : U.family.IsPointOf 𝔪 a (datumPoint 𝔪 a).1 := by grind [datumPoint]

lemma datumPoint_eq_iff : U.datumPoint 𝔪 a = datumPoint 𝔪 b ↔ ∃ z, a.IsLevelIso (levelGU _ D.𝔑 ⊓
  levelGU _ 𝔪) z b := OverMorphism.ext_iff.trans (isPointOf_datumPoint.eq_iff isPointOf_datumPoint)

instance : HasProjEmbedding X.A.hom := ⟨X.embeds⟩

instance : HasProjEmbedding (X.fibrePower κ).hom := .pi (𝟙 _)

instance : HasProjEmbedding C.W.hom := .pi C.incl
