import Lib.LocalGL.Iwahori.SortedExponents
import Lib.Adelic.CuspForms.FormRepresentation

/-! Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

Part of: Congruence subgroups and level structures of adelic groups (known result; see
Lib.Adelic.Unitary.CongruenceLevel).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Forms spherical off S; simultaneous diagonalisation of Hecke operators; levels off finite
sets. Local component of a form: smooth, admissible, translates keep the Hecke eigensystem. -/

variable {E n : Type} [Field E] [CMType E] [Fintype n] {V : Space E n 1} {κ : Weight E}
  {w : FinPlace E} (hw : _ ≠ w)

/-- A form f has Hecke polynomial P at a split place w if and only if K_w fixes f and there are
scalars t_j with T_{w,j} f = t_j f for all j and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}. -/
lemma hasHeckePolyAt_iff {f w} hw {P} : HasHeckePolyAt f.1 w hw P ↔
  f ∈ sphericalAt (V.formTranslation κ) w ∧ ∃ t, P
  = heckePoly w.q (Fintype.card n) t ∧ ∀ j, heckeSplit (V.formTranslation κ) hw j f = t j • f := by
  simp [HasHeckePolyAt, Subtype.ext_iff]
  congr!; exact .symm (map_heckeSplit _ _ (V.forms κ).subtype)

/-- For a split place w, the open subgroup of the g in G_f that lie in H once their components
at w and w̄ are replaced by 1. -/
noncomputable def offPartComap (H : OpenSubgroup (Gf E n)) := H.comap
    (.mk' (fun g ↦ g * (atSplit hw (g.atPlace w))⁻¹) (by simp [(Gf.commute_supportedOn_trivialOn
  (atSplit_mem_supportedOn _ _) _).inv_left.eq, mul_assoc])) (by simp; fun_prop)

/-- A finite-dimensional space M of forms fixed by the integral points trivial at S, and stable
under all T_{w,j} at split w with w, w̄ ∉ S, is spanned by its elements that are Hecke
eigenvectors off S (`IsSphericalOff`). -/
lemma le_span_isSphericalOff {S : Finset _} M (h : M ≤ levelSpace (V.formTranslation κ) (Kf .. ⊓
  Gf.trivialOn n S)) [Module.Finite ℂ M] (T : ∀ w hw, w ∉ S → star w ∉ S → ∀ j, ∀ f ∈ M, heckeSplit
  (V.formTranslation κ) (w := w) hw j f ∈ M) : M ≤ .span ℂ {f ∈ M | ∃ P, IsSphericalOff S f.1 P} :=
  ((V.exists_isUnitary_formTranslation κ).choose_spec.le_span_hecke_eigenvectors (by grind
  [star_star]) (fun w (o : w.IsSplit ∧ _) ↦ h.trans (And.elim levelSpace_le_sphericalAt o.2)) (by
  tauto)).trans (Submodule.span_le.2 fun _ ⟨m, c, _⟩ ↦ by_cases (by aesop) (Submodule.subset_span
  ⟨m, _, ·, by simpa [Subtype.ext_iff] using h m, fun w _ a b ↦ (hasHeckePolyAt_iff _).2
  ⟨levelSpace_le_sphericalAt a b (h m), dite _ (c ⟨⟨w, ·⟩, ·⟩) default, rfl, by aesop⟩⟩))

variable {E n : _} [Field E] [CMType E] [Fintype n]
  (V : Space E n 1) (κ : Weight E) {w : FinPlace E} (hw : _ ≠ w)

/-- For a split place w, the homomorphism GL_N(E_w) → G_f, N the cardinality of n, given by a
chosen numbering of n followed by `atSplit`. -/
noncomputable abbrev embedAtSplit {E : _} {n : _} [Field E] [NumberField E]
    [NumberField.IsCMField E] [Fintype n] {w : FinPlace E} (hw : _ ≠ w) :=
  (atSplit hw).comp (reindexGL (Fintype.equivFin n)).symm.toMonoidHom

/-- The representation of GL_N(E_w), N the cardinality of n, on forms of weight κ on V at a
split place w, through a chosen numbering of n. -/
noncomputable abbrev localFormRep := Rep.of ((V.formTranslation κ).comp (embedAtSplit hw))

open Set Fintype Submodule Module End Gf

attribute [local simp] atPlace_atSplit_of_ne mem_intGL

variable {V} {κ} {hw} {x : ↑(localFormRep V κ hw)}

instance : IsSmoothRep (localFormRep V κ hw).ρ := ⟨fun x ↦ .mono ((((continuous_atSplit hw).comp
  (.units_map _ (by simp; fun_prop))).1 _ x.2.1).mem_nhds (by simp)) fun _ ↦ Subtype.ext ∘ funext⟩

instance : Module.Finite ℂ ((cyclicSpan (localFormRep V κ hw).ρ x).submoduleOf (levelSpace
  (localFormRep V κ hw).ρ proIwahori)) := .of_fg (fg_of_fg_map _ (by simp) ((Finite.iff_fg.1
  (V.finite_formTranslation_levelSpace κ (offPartComap hw ⟨_, x.2.1⟩ ⊓ .comap _ (continuous_atPlace
  w) (.comap (reindexGL (equivFin n)).toMonoidHom (.units_map _ (by simp; fun_prop)) ⟨_,
  isOpen_proIwahori⟩)).2)).of_le (image_subset_iff.2 fun z h ⟨_, a, b⟩ ↦ (LinearMap.eqOn_span
  (eqOn_range.2 (by ext : 3; exact .trans (by simp [(commute_supportedOn_trivialOn
  (atSplit_mem_supportedOn _ _) _).right_comm, ← mul_assoc]) (a _))) h).trans (z.2 ⟨_, b⟩))))

