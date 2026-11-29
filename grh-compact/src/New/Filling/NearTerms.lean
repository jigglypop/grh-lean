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

/-- Siegel's lemma: a subspace T of E^κ of codimension s is the orthogonal of s nonzero vectors
X_i of E^κ ∩ uÔ^κ with (∏‖X_i‖)^(2f) ≤ (8fs·rd_E)^(fs)·d, ‖·‖ Euclidean over all f infinite
places, d the discriminant `Filling.sublatticeDisc` of T ∩ uÔ^κ.

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). -/
lemma Filling.siegel_lemma {E} [Field E] [CMType E] [StablyUnram E] {κ} [Fintype κ] u {T : Submodule
  E _} {s} (hs : finrank E T + s = card κ) : ∃ X : Matrix (Fin s) κ E, Xᵀᴴ.mulVecLin.ker = T ∧
  (∀ i, X i ∈ ((stdSpace ..).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
  (∏ i, ‖((stdSpace ..).move (1, u)).archCoords (X i)‖) ^ (2 * numInfPlaces E) ≤
  (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) * sublatticeDisc u.1.3 T := by
  rw [sublatticeDisc]; obtain ⟨m, ⟨hm, p, o, hp⟩, x, b, ⟨k⟩, hx, e⟩ := sublatticeBasis u.1.3 T
  obtain ⟨_, h₁, y, a, ⟨l, hl⟩, hy, rfl⟩ := sublatticeBasis u.1.3 _ (s := s) (add_left_cancel
    (xᴴ.mulVecLin.finrank_range_add_finrank_ker.trans (by
    rw [LinearMap.range_eq_top.2 (⟨kᴴ *ᵥ ·, _⟩)] <;> simp_all [← conjTranspose_mul])))
  obtain ⟨Z, f, t, w⟩ := congr($(mul_eq_zero_of_range_le_ker hy.le)ᴴ), exists_mul_add_mul_eq hy.ge
  have := (jacobi_perp_discriminant (by simp [_root_.IsUnimodular]) hm h₁
    ((U.gram_invariant u⁻¹ ..).trans
    (by simpa [e, finAdeleMat_conjTranspose] using congr(b.1ᴴ * finAdeleMat $Zᴴ * a.1))) (by aesop)
    (diagonal 0) 1 rfl (by tauto)).2
  choose r _ hr using fun v ↦ exists_orthonormal_mul id ⟨_, by simpa using congr($(hl).map (Φ v))⟩
  choose B z g H using minkowski_second (mkAdelicGL (r, a))
  have j := h₁.1.mul (N := a.2 * finAdeleMat Bᵀ) fun j i ↦ snd_sum.subst ((g.2 i).1 j)
  have c v := congr(‖det $(hr v)‖)
  simp [← map_conjTranspose, field, ← Matrix.map_mul, ← (yᴴ.map _).mul_assoc,
    ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← finAdeleMat_conjTranspose, fromBlocks_add, ← fromRows_zero, by simpa using
    (U.gram_invariant u⁻¹ (b := Fin ·) (diagonal 1))] at c this H hp j Z
  use (y *ᵥ B ·), hx ▸ le_antisymm (a := (y * Bᵀ)ᴴ.mulVecLin.ker) (fun v h ↦ ⟨tᴴ *ᵥ v, by
    simpa [g] using congr($wᴴ *ᵥ v - fᴴ *ᵥ Bᵀᴴ⁻¹ *ᵥ $h)⟩) (by simp [LE.le, Z]), fun i ↦ ⟨(by
    simpa [↓move_vecAtPoint, mulVec, Space.vecAtPoint, dotProduct, snd_sum] using! j · i), fun z ↦
    g.1 (det_eq_zero_of_row_eq_zero i (by simpa [hl] using congr((l *ᵥ $z) ·)))⟩
  grw [← H, mul_right_comm, ← le_mul_of_one_le_left (by positivity), ← zpow_natCast 2, zpow_comm,
    zpow_sum_of_ne_zero (by simp), zpow_natCast, ← (g.2 _).2]
  gcongr; simpa [archCoords, ↓move_vecAtPoint, Space.vecAtPoint, PiLp.norm_eq_of_L2, sum_prod_type,
    mulVec_eq_sum, fst_sum, -coe_units_inv, ↓mulVec_mulVec] using!
    congr(√(∑ v, $(sum_norm_sq_mulVec_of_isometry (hr v) ((r v).2 *ᵥ _)))).le
  erw [← this, ideleAbs_det_mkAdelicGL, genIndex_eq_inv_finIdeleAbs a.det]
  simpa [field, c, ← Finset.prod_mul_distrib, Real.sqrt_prod, abs_norm_eq_prod_norm_sq,
    finIdeleAbs] using (AddSubgroup.relIndex_eq_one.2 fun v ↦ (by simpa [hp] using o.mulVec ·)).ge

/-- For finite adelic unitary u let d(T) be the discriminant `Filling.sublatticeDisc` of T ∩ uÔ^κ.
Over all subspaces T of E^κ of codimension s, ∑d(T)^(−(k+1)) ≤ (200fk·rd_E)^(f(k+1)s), where k =
|κ| and f is the number of infinite places. -/
lemma Filling.tsum_sublatticeDisc_inv_le {E} [Field E] [CMType E] [StablyUnram E] {κ} [Fintype κ]
  (u : Gf E κ) s : ∑' T : Submodule E _, ite (finrank E T + s =
  card κ) (ENNReal.ofReal (sublatticeDisc u.1.3 T ^ (card κ + 1))⁻¹) 0 ≤ .ofReal
  ((200 * (numInfPlaces E * card κ) * rootDiscr E) ^ (numInfPlaces E * (card κ + 1) * s)) := by
  have O (x : {x ∈ ((stdSpace ..).move (1, u)).baseLattice | x ≠ 0}) :=
    (one_le_firstMinimum).trans (x.2.rec firstMinimum_le)
  choose a b using tsum_inv_pow_le_of_separated one_pos (fun x y _ ↦ by
    simpa using O ⟨x - y, by aesop⟩) O
  grw [(by ring : 200 = (5 / 1 : ℝ) ^ 2 * 8), rootDiscr, mul_assoc, mul_assoc, pow_mul, mul_pow,
    ← pow_mul, ofReal_pow, ← b, ← tsum_mul_right, ofReal_tsum_of_nonneg _ ((a _).mul_right _), ←
    Fin.prod_const, ← tsum_prod_le_prod_tsum, ← tsum_fiberwise _ fun X ↦
    (Subtype.val ∘ X)ᵀᴴ.mulVecLin.ker]
  gcongr; split_ifs with hs
  choose X e h H using siegel_lemma u hs; have := Finset.univ.one_le_prod₀ fun i _ ↦ O ⟨_, h i⟩
  grw [← ENNReal.le_tsum ⟨(⟨_, h ·⟩), e⟩, ← ofReal_prod_of_nonneg, ← one_div,
    sublatticeDisc, div_le_of_le_mul₀] <;> try positivity
  simp [field, Finset.prod_pow, sublatticeDisc, rootDiscr] at *
  grw [← mul_assoc, pow_mul, H, s.le_add_left, hs]
  ring_nf; all_goals simp [mul_add, NeZero.one_le] <;> bound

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

lemma star_mul_last_eq_of_frameImage_eq (e : frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y) :
  star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top := by simpa [↓frameImage_one_mulVec,
  middleGram, field] using (e ▸ frameImage_mulVec γ y ▸ U.form_mulVec_mulVec ..:)

lemma frameProducts_mulVec_of_frameImage_eq (e : frameImage 1 *ᵥ x = frameImage γ.1.1 *ᵥ y) :
  S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top) := by
  simp [frameGram_eq_frameImage, ← e, middleGram]

lemma eq_zero_of_ratMiddle_form_eq_zero (hv : v (.inr ()) = 0) (h : star v ⬝ᵥ S.ratMiddle E *ᵥ
  v = 0) : v = 0 := by simpa [middleGram, *, conj_mul'] using congr(Φ ofNonempty $h)

lemma mul_mem_boxedPoints_iff {u} (hu : ∀ v, u v ∈ besselU0) : u * y ∈ S.boxedPoints ↔
  y ∈ S.boxedPoints := by simp_all [boxedPoints,
  besselSize_besselS_mul (mem_unitriGroup_of_mem_besselU (hu _).1), frameVector_mul, mem_sup_left]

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

lemma IsNear.norm_frameProducts_le [S.IsAdmissible] : S.IsNear γ → ‖Φ w (S.frameProducts γ a b)‖ ≤
  S.b ^ (5 * 𝔰.n ^ 2) | ⟨y, h, k⟩ => (by
  obtain ⟨t⟩ := norm_realFrameGram_le_mul (S.ratToInf γ w) (y w) a b, S.thousand_le_b
  simp [boxedPoints, boxSize, forall_and, -forall_fin_succ'] at *
  nth_grw 1 [← one_le_abs_kappa, h.1, k.1, N_le] at t <;> simp [field] at *
  grw [t]; gcongr <;> nlinarith [S.ϱ_le])

include k

lemma termsOver.eq_and_mem_classUnip₀ [S.IsAdmissible]
    {d} (h : u ∈ S.termsOver c r d) (e : frameImage γ =
  frameImage u.1.1) : c' = d ∧ γ⁻¹ * u ∈ S.classUnip₀ c' := eq_and_mem_classUnip_of_besselS (by
  simp [mem_besselS_iff_frameImage, ↓frameImage_inv_mul_eq_iff.2 e]) (by simpa using! mul (inv k) h)
    |>.imp_right fun b ↦ ⟨b, b.1, fun i _ ⟨a, h⟩ ↦ h ▸ congrFun₂ (frameImage_inv_mul_eq_iff.2 e) ..⟩

lemma isIntegral_frameProducts : IsIntegral ℤ (S.frameProducts γ a b) := by
  simpa using congr($frameGram_termPosition a b).subst
    (S.isUnimodular_latMiddle.splitGram.isIntMatrix.mul (termsOver.isIntMatrix_termPosition k) _ _)
