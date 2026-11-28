import Lib.Shimura.IntegralModel.NeatLevel
import New.RealPlace.FrameNorm
import New.Filling.GramLiouville
import New.Filling.StableCells

/-! Lemmas on lattices, strong approximation, freeness and frame data used for near terms.

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). Here it is stated for lattices in
the genus of the standard hermitian lattice over a CM field containing the 5040th roots of unity. A
subspace is cut out by lattice vectors whose norms have product bounded by its discriminant, with a
crude constant in the degree, the codimension and the root discriminant. Source: E. Bombieri, J.
Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

This file: Siegel's lemma for hermitian lattices; convergence of height zeta function of subspaces.
Unipotent strong approximation, and its use with freeness on the filling data. Norm identity for
frames, integrality and size of minors of near terms, numerics. -/

section

open Module ENNReal Fintype MatMul Matrix NumberField Prod Space

section

variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {𝔰 : Shape}

noncomputable instance : TraceOne (𝔸f E) := ⟨(2⁻¹ : E), by norm_num [← map_add]⟩

attribute [local simp] Filling.ratToFin_toBesselH Filling.termPosition mul_assoc

end

attribute [local simp] Filling.ratToFin_toBesselH Filling.termPosition mul_assoc

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

@[simp] lemma Filling.unipotentChar_one : S.unipotentChar 1 = 1 := by simp [unipotentChar,
  simpleRootSum_eq_zero_of_mem_besselH]

/-- If u, v ∈ 𝖴 and h ∈ H are finite adelic points with u⁻¹ h⁻¹ v h ∈ K(g), then the character
`Filling.unipotentChar` takes the same value at u and v. -/
lemma Filling.unipotentChar_eq_of_mem_principalLevel {u v} (hu : u ∈ besselU) (hv : v ∈ besselU) g
    (hk : u⁻¹ * ((S.inclHFin g)⁻¹ * v * S.inclHFin g) ∈ S.principalLevel) : S.unipotentChar v =
  S.unipotentChar u := by erw [← mul_one (S.unipotentChar u), ← S.selfDualChar_eq_one_of_mem _
  (inv_mul_simpleRootSum_mem (S.principalLevel_eq_unitaryLevel.le hk)),
  ← S.selfDualChar.map_add_eq_mul, ← mul_add, ← simpleRootSum_mul] <;> grind [unipotentChar,
  simpleRootSum_mul, mul_mem, inv_mem, mem_unitriGroup_of_mem_besselU,
  mem_unitriGroup_of_mem_floorGroup, mul_inv_cancel_left, inclHFin_mem_besselH]

/-- Under the standing hypotheses, a rational element γ of the Bessel subgroup S that is a term
over (c, 1, c') forces c = c' and lies in 𝖴_c(g). -/
lemma Filling.eq_and_mem_classUnip_of_besselS [ok : S.IsAdmissible] {c d γ} (h : γ ∈ besselS) (o :
  S.termPosition c d γ ∈ S.principalLevel) : c = d ∧ γ ∈ S.classUnip c :=
  have ⟨_, u, η, _⟩ := exists_besselU_mul_toBesselH h; fun _ : c = d ∧ η = 1 ↦ by simp_all
    [classUnip] (eq_and_eq_one_of_doubleCoset_rep (·.out_eq) ((map_eq_one_iff _ Fact.out).1 <|
    (aut_columnLevel ..).le ⟨⟨·, rfl⟩, ·⟩) η (by simp_all [ok.1, principalLevel_eq_unitaryLevel,
    ↓mem_unitaryLevel_of_besselU_mul (u.termPosition_mem_besselU c) (inclHFin_mem_besselH _)]))

end

namespace Filling

open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin Classical Nat
variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G} {E : Type}
  [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c : S.Classes} {c' : S.Classes} {r : S.GRes}
  {x : Fin (𝔰.ϱ + 1) → E} {y} (v)

lemma frameImage_inv_mul_eq_iff : frameImage (s⁻¹ * s').1.1 = frameImage 1 ↔ frameImage s.1.1 =
  frameImage s' := s.1.4 ▸ comm.trans s⁻¹.1.1.mul_right_inj_of_invertible

attribute [local simp] frameBox frameDisc funext_iff classBasis toBesselH forall_fin_succ'
  besselLatticeBasis Matrix.mul_apply mul_conj'
  Finset.sum_eq_zero_iff_of_nonneg frameImage_one_mulVec mulVec dotProduct Ne.pos splitGram

attribute [local simp ←] pow_add pow_mul mulVec_mulVec

lemma eq_zero_of_ratMiddle_form_eq_zero (hv : v (.inr ()) = 0) (h : star v ⬝ᵥ S.ratMiddle E *ᵥ
  v = 0) : v = 0 := by simpa [middleGram, *, conj_mul'] using congr(Φ ofNonempty $h)

lemma _root_.IsNormalForm.ratToInf {j} : IsNormalForm j γ → IsNormalForm j (S.ratToInf γ v)
  | ⟨_, hc, h⟩ => ⟨_, by simpa using congr(Φ v $hc), fun a ↦ (by
  choose x y e h using h a ·; let d := (S.basisScale v (𝔰.besselFrame a) / S.basisScale v ·)
  refine ⟨d ∘ 𝔰.besselFrame * Φ v ∘ x,
    d ∘ 𝔰.besselFrame * Φ v ∘ y, ?_, ?_⟩; convert congr(d * Φ v ∘ $e)
  all_goals simp [mulVec_eq_sum, mul_sum]; grind [basisScale_ne_zero])⟩

lemma termsOver.isIntMatrix_termPosition : γ ∈ S.termsOver c r c' →
  IsIntMatrix (Ô E) (S.termPosition c c' γ).1.1 | ⟨k, _, e⟩ => e ▸ k.2.isIntMatrix

lemma classCoord_conj_splitGram c : (S.classCoord c)ᴴ * (S.latMiddle _).splitGram * S.classCoord c =
  (S.ratMiddle _).splitGram := gram_inv_of_gram_eq
  (gram_mul_of_gram_eq (toBesselH _ _ _).2 (gram_besselLatticeBasis _ _ S.piBar_mul_star))

lemma frameImage_termPosition : frameImage (S.termPosition c c' γ) = S.classCoord c * finAdeleMat
  (frameImage γ.1.1) := coe_termPosition c .. ▸ frameImage_mul_of_mem_agreeWithOneOn (by simp) _

lemma frameGram_termPosition : (S.latMiddle _).frameGram (S.termPosition c c' γ) =
  finAdeleMat (S.frameProducts γ) := by
  simp [frameGram_eq_frameImage, frameImage_termPosition, ← classCoord_conj_splitGram c,
    ← Matrix.mul_assoc, map_splitGram_ratMiddle, -splitGram]
  congr; simp [classCoord, ← ext_iff]

variable (k : γ ∈ S.termsOver c r c') (l : Fin (𝔰.ϱ + 1 + 1))
  (w : NumberField.InfinitePlace E) (a : Fin (𝔰.ϱ + 1)) (b : Fin (𝔰.ϱ + 1))

/-- An isometry s lies in the Bessel subgroup S if and only if, for every vector f_a of the
frame (e₁, …, e_ϱ, z), the difference s f_a − f_a lies in the span of the earlier frame
vectors. -/
lemma mem_besselS_iff_frameImage : s ∈ besselS ↔ ∀ i a, a.1 ≤ FI.level i → frameImage s.1.1 i a =
  frameImage 1 i a := by simp [mem_unitriGroup, FI.level]; grind

lemma pow_le_tailScale {e} (h : e ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E) : S.b ^ e ≤ S.tailScale := by
  rify at h; grw [tailScale, ← rpow_natCast, ← S.pow_le_k,
    rpow_le_rpow_left_iff] <;> grind [thousand_le_b]

lemma of_size_bounds {p : Prop} (h : 2 ≤ S.g → 2 ≤ S.tailScale → 1000 ≤ S.b → 2 ≤ S.b → 0 ≤
  S.besselEnergy → 0 ≤ S.mainEnergy → 0 < S.N →
  0 < S.unipCovolume → 0 < S.b → 1 ≤ S.b → 0 < .card (S.reducedImage besselS) → p) : p := by
  have : 0 ≤ S.mainEnergy := div_nonneg (by simp) (mul_pos S.besselDegree_pos (mass_pos ..)).le
  apply h <;> simp [this, besselEnergy, field, two_le_iff,
    Nat.Prime.ne_one, unipCovolume_pos] <;> grind [S.pow_le_tailScale NeZero.one_le, thousand_le_b]

include k

lemma termsOver.eq_and_mem_classUnip₀ [S.IsAdmissible]
    {d} (h : u ∈ S.termsOver c r d) (e : frameImage γ =
  frameImage u.1.1) : c' = d ∧ γ⁻¹ * u ∈ S.classUnip₀ c' := eq_and_mem_classUnip_of_besselS (by
  simp [mem_besselS_iff_frameImage, ↓frameImage_inv_mul_eq_iff.2 e]) (by simpa using! mul (inv k) h)
    |>.imp_right fun b ↦ ⟨b, b.1, fun i _ ⟨a, h⟩ ↦ h ▸ congrFun₂ (frameImage_inv_mul_eq_iff.2 e) ..⟩

lemma isIntegral_frameProducts : IsIntegral ℤ (S.frameProducts γ a b) := by
  simpa using congr($frameGram_termPosition a b).subst
    (S.isUnimodular_latMiddle.splitGram.isIntMatrix.mul (termsOver.isIntMatrix_termPosition k) _ _)
