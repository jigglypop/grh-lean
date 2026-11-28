import Lib.PadicHodge.WachKisin.HodgeFrame

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Maps θφ^{-n}; tilt elements fixed by the fixer of S approximated from S (Ax). S-linear
maps extend from A_inf to B+; closure of S[1/p] and its properties. -/

open Algebra _root_.RingHom Amax BPlus Ideal NeZero OC RingEquiv Set Witt WittVector nonZeroDivisors

attribute [-simp] map_smul

variable {p : ℕ} [ThePrime p] (c : Lift.Chart) {m : FrobGal} {y : BPlus} (n : ℕ)

/-- The ring homomorphism θ ∘ φ^{−n} from A_inf to O_C. -/
noncomputable def Lift.thetaPhiInv := theta.comp ((ofBijective _ frobEnd_bijective)⁻¹ ^ n).toRingHom

@[simp] lemma Lift.thetaPhiInv_succ a :
    thetaPhiInv (n + 1) (frobEnd a) = thetaPhiInv n a := congr(thetaPhiInv n $(symm_apply_apply ..))

@[simp] lemma Lift.thetaPhiInv_smul (g : Gp p) : ∀ a, thetaPhiInv n (g • a) = g • thetaPhiInv n a :=
  n.rec (theta_smul g) fun _ ↦ frobEnd_bijective.2.forall.2 ∘ by simp

lemma Lift.frobE_dvd_iff {c : Lift.Chart} {n a} : (c.frobE n).1 ∣ a ↔
  thetaPhiInv n a = 0 := by erw [c.coe_φ_pow, theta_eq_zero_iff_xi_dvd,
  ← c.associated_E_xi.dvd_iff_dvd_left, inv_pow, ← map_dvd_iff_dvd_symm (_ : RingAut _)]; simp

namespace Lift.Chart

/-- For a chart and n, the Z_p-algebra homomorphism S → C_p given by restricting θ ∘ φ^{−n} to
S. -/
noncomputable abbrev thetaPhiInvS : c.S →ₐ[ℤ_[p]] ℂ_[p] :=
  toPadicIntAlgHom ((thetaPhiInv n).comp c.S.val)

/-- Let K be a Q_p-subalgebra of C_p and y in Q̄_p. If every g in G_p fixing all those
θφ^{−n}(s), n ≥ 0, s in S, that lie in K also fixes y, then y lies in K. -/
lemma mem_of_fixed_thetaPhiInvS {K : Subalgebra ℚ_[p] _} {y} (h : ∀ g : Gp p,
  (∀ n, ∀ x ∈ (c.thetaPhiInvS n).range, x ∈ K → g • x = x) → g y = y) : ↑y ∈ K :=
  (InfiniteGalois.fixedField_fixingSubgroup (subalgebraEquivIntermediateField
  (K.comap (algHom ..)))).le (x := y) fun g ↦ h _ fun n _ s ↦ (IsAIC.mem_range_of_isIntegralElem
  ((IsIntegral.of_mem_of_fg _ · _ s) ((Submodule.fg_range ((c.thetaPhiInvS n).toLinearMap
  ∘ₗ
  ((Pi.basisFun ..).constr ℕ (c.z ^ ·.1)).restrictScalars _)).of_le (range_subset_iff.2
  (c.exists_dvd_sub_sum_z_pow n rfl · |>.imp (by simp_all [dvd_iff_coe_dvd, frobE_dvd_iff]
  ))))).tower_top).rec fun x ↦ (· ▸ (.trans (smul_coe_Cp ..) congr($(g.2 ⟨x, ·⟩))))

attribute [-instance] NormedAlgebra.toAlgebra NormedSpace.toModule Subalgebra.isScalarTower_left

attribute [-simp] IsEmpty.forall_iff LinearMap.map_smul_of_tower isUnit_map_iff

lemma _root_.Lift.eq_zero_of_p_pow_amaxImage (h : ∀ n, ∃ w ∈ amaxImage, y = p ^ n * w) :
  y = 0 := let ⟨_, ⟨b, _⟩, _⟩ := h 0
  by grind [@eq_of_forall_pow_dvd_sub _ _ b 0 p _ (by simp_all [← injective_Amax_BPlus.eq_iff,
    amaxImage, dvd_def])]

lemma _root_.Lift.map_p_pow_mul {F} [FunLike F BPlus BPlus] [AddMonoidHomClass F _ _] (G : F) n y :
    G (p ^ n * y) = p ^ n * G y := by grind [map_nsmul G (p ^ n)]

lemma _root_.Lift.smul_mem_amaxImage : ∀ y ∈ amaxImage, m • y ∈ amaxImage := by simp [amaxImage]

/-- The structure ring homomorphism from A_inf to B^+. -/
noncomputable abbrev ainfToBPlus := algebraMap Ainf BPlus

lemma theta_z_dvd_p : theta c.z ∣ p := by grw [c.dvd_iff_coe_dvd.1 c.z_dvd_E_sub_p]; simp [theta_E]

lemma theta_z_ne_zero : theta c.z ≠ 0 := ne_zero_of_dvd_ne_zero out c.theta_z_dvd_p

/-- The S-subalgebra S_B of those y in B^+ whose multiplication commutes with every S-linear
endomorphism of B^+ that maps the image of A into itself. -/
noncomputable def bicommutant :=
  Subalgebra.comap (lmul c.S _) (.centralizer _ {G | ∀ y ∈ amaxImage, G y ∈ amaxImage})

@[simp] lemma ainfToBPlus_mem_bicommutant {c : Chart} (s : c.S) : ainfToBPlus s ∈ c.bicommutant :=
  c.bicommutant.2 s

attribute [local simp] mem_span_singleton IsUnit.ne_zero IsUnit.pow map_p_pow_mul ne pow_mem

/-- Every S-linear map f from A_inf to itself extends, along A_inf → B^+, to an S-linear map
from B^+ to itself that sends the image of A into itself. -/
lemma exists_extendToBPlus (f : _ →ₗ[c.S] _) : ∃ G :
  _ →ₗ[c.S] _, (∀ a, G (ainfToBPlus a) = ainfToBPlus (f a)) ∧ ∀ y ∈ amaxImage, G y ∈ amaxImage := by
  let i := (IsScalarTower.toAlgHom c.S Ainf Amax).toLinearMap
  have K {n a} := p_pow_dvd_of_mem_pow ∘
    (by simpa [span_singleton_eq_span_singleton.2 c.associated_E_xi, span_insert,
    Ideal.map_pow, Ideal.map_sup] using ((span {↑p, c.E} ^ n).smul_top_le_comap_smul_top f ·)) ∘
    @Amax.mem_span_pow_of_p_pow_dvd _ _ a n
  let F := ((primaryComponent _ (span {↑p})).comap (i.prod (i ∘ₗ f)).range.mkQ).subtype
  choose G₀ h₀ using (by simpa [span_singleton_pow, F, i, LE.le, primaryComponent_mem,
    ← Submodule.Quotient.mk_smul, @smul_def _ Amax, Function.Surjective,
    Submodule.Quotient.forall] using (exists_adic_extension (span {↑p}) (.fst .. ∘ₗ F)
    (.snd .. ∘ₗ F)) :) (let ⟨d, a, w, e⟩ := ·.exists_algebraMap_eq_p_pow_mul_sub 1
    ⟨_, ⟨_, d, a, e, (K ⟨_, e⟩).choose_spec⟩, by simp⟩) fun n x z m a _ _ ↦ by
    grw [← le_self_add]; simpa [*, pow_add, mul_dvd_mul_iff_left] using @K (m + n) a
  have := (map_natCast (algebraMap c.S Amax) p ▸ isLocalizationAway_p_bPlus :)
  let j := (IsScalarTower.toAlgHom c.S Amax BPlus).toLinearMap
  have H := IsLocalizedModule.map_apply (.powers ↑p) j j G₀
  exact ⟨_, (by erw [H, h₀ _ _ 0 ·] <;> bound), by simp_all [amaxImage, j]⟩

/-- For an S-linear map f: A_inf → A_inf, a chosen S_B-linear extension f̂: B^+ → B^+ that maps
the image of A into itself. -/
noncomputable def extendToBPlus f := (c.exists_extendToBPlus f).choose

lemma extendToBPlus_ainfToBPlus f a : c.extendToBPlus f (ainfToBPlus a) =
  ainfToBPlus (f a) := by grind [extendToBPlus]

lemma extendToBPlus_mem_amaxImage f : ∀ y ∈ amaxImage,
  c.extendToBPlus f y ∈ amaxImage := by grind [extendToBPlus]

/-- The extension to B^+ of an S-linear map f on A_inf is S_B-linear: it commutes with
multiplication by every y in S_B. -/
lemma extendToBPlus_mul f (h : y ∈ c.bicommutant) x : c.extendToBPlus f (y * x) =
  y * c.extendToBPlus f x := congr($(h _ (c.extendToBPlus_mem_amaxImage f)) x)

/-- For a chart and an index i, the S-linear endomorphism λ̂_i of B^+ extending the coordinate
λ_i: A_inf → S ⊂ A_inf (`Lift.Chart.extendToBPlus`). -/
noncomputable abbrev extendedCoord i :=
  c.extendToBPlus (Algebra.linearMap .. ∘ₗ c.adicBasis.coord i)

attribute [local simp] smul_def extendToBPlus_mem_amaxImage extendToBPlus_ainfToBPlus
  extendToBPlus_mul smul_mem_amaxImage mul_assoc pow_add

lemma eq_zero_of_ainfToBPlus (G : _ →+ _) (hA : ∀ y ∈ amaxImage, G y ∈ amaxImage) (h : ∀ a,
  G (ainfToBPlus a) = 0) : G y = 0 := eq_zero_of_p_pow_amaxImage
  (let ⟨_, _, w, _, e⟩ := y.exists_Ainf_approx · 0; ⟨G w, by simpa [*, -e] using congr(G $e)⟩)

lemma smul_extendToBPlus_mem_bicommutant {f} (h : ∀ a, m • f a ∈ c.S) : m • c.extendToBPlus f y ∈
  c.bicommutant := fun G _ ↦ by ext; simpa [mul_left_comm (m • _)] using
  (fun w : amaxImage ↦ eq_zero_of_ainfToBPlus (.comp (G * .mulRight _ w -
  .mulRight _ (G w)).toAddMonoidHom (m • c.extendToBPlus f)) (by aesop)
  (by simpa using G.2 ⟨_, h ·⟩ _)) ⟨_, _, exists_p_pow_mul_eq_amax.choose_spec.choose_spec.symm⟩

/-- For each coordinate λ_i: A_inf → S of the chosen topological basis of A_inf over S, its
extension to B^+ takes all its values in S_B. -/
lemma extendedCoord_mem_bicommutant i y : c.extendedCoord i y ∈ c.bicommutant :=
  (one_smul ..).subst (c.smul_extendToBPlus_mem_bicommutant (by simp))

lemma mem_bicommutant_of_mul {u v} : v ∈ c.bicommutant → v ≠ 0 → v * u ∈ c.bicommutant →
  u ∈ c.bicommutant := by simp_all [bicommutant, Subalgebra.mem_centralizer_iff, DFunLike.ext_iff]

lemma exists_bicommutant_mul_p_eq_one : ∃ u ∈ c.bicommutant, u * p = 1 :=
  ⟨↑isUnit_p.unit⁻¹, by simp [c.mem_bicommutant_of_mul (v := p)]⟩

/-- The extension to B^+ of the coordinate λ₀ at the distinguished index i₀ of the topological
basis of A_inf over S is the identity on S_B. -/
lemma extendedCoord_oneIndex_eq_self (hy : y ∈ c.bicommutant) : c.extendedCoord c.oneIndex y =
  y := by
  obtain _ := c.coord₀_coe 1, (c.extendToBPlus_ainfToBPlus · 1), (c.extendToBPlus_mul · hy 1); aesop

/-- For y in B^+ and m ≥ 0, for all sufficiently large finite sets F of indices, y − Σ_{i∈F} b_i
λ̂_i(y) lies in p^m A, where λ̂_i extends the i-th coordinate of the topological basis (b_i)
to B^+. -/
lemma eventually_approx_sum_extendedCoord y m : ∀ᶠ F in Filter.atTop, ∃ w ∈ amaxImage, y - ∑ i ∈ F,
  c.adicBasis.b i • c.extendedCoord i y = p ^ m * w := (y.exists_Ainf_approx m 0).rec fun k ⟨a, w,
  hw, e⟩ ↦ (c.adicBasis.eventually_sub_sum_mem a _).mono fun F h ↦ ⟨_, .symm ⟨by
  simpa [← mul_add, map_add, ← IsScalarTower.algebraMap_apply, ↓@commutes c.S,
    sub_eq_iff_eq_add] using congr((1 - ∑ i ∈ F, c.adicBasis.b i • c.extendedCoord i) $e -
    algebraMap _ _ $((p_pow_dvd_of_mem_pow ((c.exists_maxIdeal_pow_le (k
    + m)).choose_spec h)).choose_spec.symm)), add_mem (sub_mem hw (sum_mem (by aesop))) ⟨_, rfl⟩⟩⟩

/-- For a chart, the Frobenius φ of B^+ maps the subring S_B into itself. -/
lemma frobEnd_mem_bicommutant : y ∈ c.bicommutant → frobEnd y ∈ c.bicommutant :=
  (extendedCoord_oneIndex_eq_self _ · ▸ smul_extendToBPlus_mem_bicommutant _ fun _ ↦ («φ» _ _).2)

/-- Let ν in S have ξ ∈ (p, ν)A_inf, and let λ₀ be the coordinate that is the identity on S. For
b in A and M ≥ 0, p^M λ̂₀(b) = s + ν^M w with s in S, w in S_B. -/
lemma exists_pow_mul_extendedCoord_eq_add (ν : c.S) (h : ∃ b, ν.1 ∣ xi - p * b) (b : Amax) M : ∃ s :
  c.S, ∃ w ∈ c.bicommutant, p ^ M * c.extendedCoord c.oneIndex (algebraMap _ _ b) =
  ainfToBPlus s + ainfToBPlus ν ^ M * w := let ⟨_, _, f⟩ := b.exists_p_pow_mul_eq_add h M
  ⟨_, _, c.extendedCoord_mem_bicommutant _ _, by
    simpa [← IsScalarTower.algebraMap_apply] using! congr(c.extendToBPlus _ (algebraMap _ _ $f))⟩

/-- For every y in S_B there are m ≥ 0, w in the coefficient ring Λ of the chart and y' in B^+
with p^m y = w + zy'. -/
lemma eventually_exists_pow_mul_eq_add_z_mul (hy : y ∈ c.bicommutant) : ∀ᶠ m in .atTop, ∃ w,
  ∃ x ∈ c.bicommutant, p ^ m * y = ainfToBPlus (algebraMap (WittFq c.f) _
  w) + ainfToBPlus c.z * x := y.exists_p_pow_mul_eq_amax.rec fun k ⟨b, hb⟩ ↦
  .mono (Filter.Ioi_mem_atTop k) fun _ h ↦ h.dest.rec fun n q ↦
  q ▸ let ⟨s, _, hx, e⟩ := c.exists_pow_mul_extendedCoord_eq_add _ c.xi_mem_span_p_z (p ^ n * b) 1
  (c.exists_z_dvd_sub_const s).imp fun _ ⟨r, h⟩ ↦ ⟨_, add_mem (ainfToBPlus_mem_bicommutant r) hx, by
    simpa [extendedCoord_oneIndex_eq_self, hy, h, mul_add, add_assoc, ← hb, mul_left_comm] using e⟩

lemma eq_zero_of_z_pow_dvd (h : ∀ n, ainfToBPlus c.z ^ n ∣ y) : y = 0 := c.7.rec fun a e ↦
  BPlus.eq_zero_of_forall_pow_dvd a (by
  simp_all (maxDischargeDepth := 4) [← e, add_mul, ← pow_mul, mul_pow, IsUnit.map, z])
