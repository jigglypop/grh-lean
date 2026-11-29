import Lib.Weil.GaussSum.LocalHomUnit
import Lib.Adelic.Witt.FrameAction

/-! General lemmas of topology (textbook or folklore).

Part of: Gauss sums of a character of the determinant over matrix rings (known result; see
Lib.Weil.GaussSum.ShearInvariance).

Set-up used by: Gauss sums of a character of the determinant over matrix rings.

This file: Schwartz-Bruhat functions, products of local fields, tame and additive characters. -/

variable {X} [TopologicalSpace X] {s : Set X} {φ Γ Y Z} {F : Type} [TopologicalSpace Γ]
  [TopologicalSpace Y]

/-- The space of locally constant, compactly supported complex functions on X that vanish
outside s. -/
def schwartzBruhat s := Submodule.ofLinearComb {f : X → ℂ | IsLocallyConstant f ∧
  HasCompactSupport f ∧ f.support ⊆ s} ⟨0, .zero, .zero, nofun⟩ fun _ ⟨f, p, _⟩ _ ⟨g, q, _⟩ a b ↦
  ⟨f.comp₂ g (a * · + b * ·), p.mul_left.add q.mul_left, by simp_all; grind⟩

lemma schwartzBruhat.comp [T2Space X] {t : Set Y} (h : φ ∈ schwartzBruhat s) {f} g (hs :
  s.MapsTo g t) (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop)
  (hi : g.LeftInverse f := by intro; aesop) : φ ∘ f ∈ schwartzBruhat t := ⟨h.1.comp_continuous hf,
  h.2.1.comp_isClosedEmbedding (hi.isClosedEmbedding hg hf), (hi · ▸ h.2.2.trans hs ·)⟩

open MeasureTheory

/-- Axioms met by a finite product of non-archimedean local fields: a locally compact ring with
Haar measure, compact open subring O of volume one, and a topologically nilpotent invertible
ϖ in O. -/
class SemilocalField F extends CommRing F, TopologicalSpace F, MeasureSpace F, IsTopologicalRing F,
    PolishSpace F, LocallyCompactSpace F, BorelSpace F, volume.IsAddHaarMeasure where
  O : Subring F
  ϖ : Fˣ
  ϖ_mem : ↑ϖ ∈ O
  isCompact_O : @IsCompact F _ O
  volume_O : volume O = 1
  isOpen_O : _root_.IsOpen O.carrier
  unif_nilpotent : IsTopologicallyNilpotent ϖ.1
  valPair : IsValuationPair O

variable [V : SemilocalField F] (χ : MulChar F ℂ)

/-- x is a unit of the subring O. -/
@[simp] abbrev IsIntegralUnit (x : F) := x ∈ SemilocalField.O ∧ ∃ s ∈ SemilocalField.O, s * x = 1

/-- `χ⁻¹` on the units of `O`, zero elsewhere. -/
noncomputable def invOnUnits x := ite (IsIntegralUnit x) (χ x)⁻¹ 0

/-- A finite ring R, a surjection π: O → R with kernel ϖO, and a primitive character η
(`IsPrimitiveMulChar`) with η∘π equal to χ⁻¹ on units, 0 on non-units. -/
class TameLocalChar where
  (ResidueRing) [commRing : CommRing ResidueRing] [finite : Finite ResidueRing] (reduction :
    V.O →+* ResidueRing) (resChar) reduction_spec : (⇑reduction).Surjective ∧ ∀ x, reduction x = 0 ↔
    SemilocalField.ϖ⁻¹.1 * x.1 ∈ SemilocalField.O
  resChar_spec : IsPrimitiveMulChar resChar ∧ ∀ x, invOnUnits χ x.1 = resChar (reduction x)

attribute [instance_reducible, instance] TameLocalChar.commRing
attribute [instance] TameLocalChar.finite

lemma isIntegralUnit_iff_isUnit {u : V.O} : IsIntegralUnit u.1 ↔
  IsUnit u := by simp [isUnit_iff_exists_inv', Subtype.ext_iff]

/-- The additive character ψ has conductor O: ψ is trivial on tO exactly when t lies in O. -/
def HasIntegralConductor (ψ : AddChar F ℂ) := Continuous ψ ∧ ∀ t,
  (∀ s ∈ SemilocalField.O, ψ (t * s) = 1) ↔ t ∈ SemilocalField.O
