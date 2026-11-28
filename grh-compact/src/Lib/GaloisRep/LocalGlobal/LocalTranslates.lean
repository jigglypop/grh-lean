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

/-- For a split place w, the open subgroup of the g in G_f that lie in H once their components
at w and w̄ are replaced by 1. -/
noncomputable def offPartComap (H : OpenSubgroup (Gf E n)) := H.comap
    (.mk' (fun g ↦ g * (atSplit hw (g.atPlace w))⁻¹) (by simp [(Gf.commute_supportedOn_trivialOn
  (atSplit_mem_supportedOn _ _) _).inv_left.eq, mul_assoc])) (by simp; fun_prop)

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
