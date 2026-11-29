import New.RealPlace.WeightPlancherel
import New.Filling.BesselSystem

/-! Tower method, with pairings of kernels bounded floor by floor. In a tower of subgroups with
measures, at a complex place or a product of finite places, a pairing of two equivariant kernels on
one floor is an integral of pairings on the next, weighted Cauchy–Schwarz and Plancherel bound it by
L² norms, and one proof gives the frequency bounds at both kinds of place. Kloosterman integrals by
induction on rank, low-rank orbital bounds, Parseval and Schur weights are known. Related work:
Jacquet, Smooth transfer of Kloosterman integrals, 2003; Michel–Ramakrishnan–Yang, Bessel periods on
U(2,1)×U(1,1), 2023; Miao, Bessel functions and Kloosterman integrals on GL(n), 2024.

This file: Local theorem: weighted bounds for pairings of cut Bessel kernels, descent between
floors.

Letters as in New.RealPlace.LevelGauge; fl_l is `Level.floorModulus`, 𝖬 is `Level.groupMeasure`,
𝗆_j is `Level.stackMeasure` 0 j, Z is `Shape.Form.frameGram`, Λ is `Gauge.Λ`, a head is
`Size.IsHead`, a position is a point of `Level.positions`. -/

noncomputable section


open Matrix MeasureTheory Measure ENNReal Fintype ComplexConjugate InnerProductSpace Level Finset
  Function RCLike Place
attribute [-simp] Subtype.forall Subtype.exists inv_mul_cancel₀
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] {ι}
  [Fintype ι] {m} {𝔰 : Shape} (j : ℕ) {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} (p q : ℕ → Aˣ)
  {ξ : Aˣ} {I : Type} [Fintype I] (W W' : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ Γ' : Gauge F)

/-- For families of units p, q, the number κ_j = ∏_{a<j} md(p_a q_a)^{d_a/2} (a counted from 0),
where d_a = |κ| − 1 + 2(ϱ − a) for a < ϱ. -/
def Level.headDensity (_ : Level ι T m) :=
  ∏ a ∈ .range j, (P.md (p a * q a) ^ (2⁻¹ : ℝ)) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))

/-- The kernel (x, y) ↦ ⟨W(x), W'(dy)⟩ pairing W with the left translate of W' by d. -/
@[simp] abbrev translatePairing d x y := ⟪W x, W' (d * y)⟫_ℂ

/-- W is a Bessel function of frequency η: bounded, measurable, with W(ux) = ψ(η σ(u))W(x) for u
in 𝖴, σ the superdiagonal sum of the frame block. -/
structure Place.IsBessel (η : Aˣ) : Prop extends IsBoundedMeasurable W where
  law : ∀ u ∈ T.besselU, ∀ x, W (u * x) = ψ (η * simpleRootSum u) • W x

/-- W is a cut Bessel function for the level: Bessel of frequency 1/g, and zero at x unless ux
lies in the box for some u in 𝖴. -/
structure Level.IsCut : Prop extends P.IsBessel W F.g⁻¹ where
  exists_mul_mem_box : ∀ {x}, W x ≠ 0 → ∃ u ∈ T.besselU, u * x ∈ F.boxSet

/-- The number 𝖭(W, W') = ∬ |⟨W(x), W'(y)⟩|², both variables integrated against θ_{ϱ+1} ∗ ⋯ ∗
θ₀. -/
def Level.pairingNorm := ∫⁻ x, ∫⁻ y, ‖⟪W x, W' y⟫_ℂ‖ₑ ^ 2 ∂F.upperMeasure 0 ∂F.upperMeasure 0

/-- At g, the product k_j(g, gx)·conj(k'_j(w⁻¹g, w⁻¹gx)) of averaged kernels. -/
def Level.formIntegrandOne d w g := F.upperPairing j (translatePairing W W 1) g (g * x) * conj
  (F.upperPairing j (translatePairing W W d) (w⁻¹ * g) (w⁻¹ * g * x))

/-- The double integral ∬ ω(στ⁻¹) k_{j+1}(σg, σgx) conj(k'_{j+1}(τw_p⁻¹g, τw_p⁻¹gx)) dθ_j(τ)
dθ_j(σ), with k_{j+1}, k'_{j+1} the averages (`Level.upperPairing`) of ⟨Wy, Wy'⟩ and ⟨Wy,
W(w_q⁻¹w_p y')⟩. -/
def Level.formIntegrand (ω : _ → ℂ) g := ∫ σ, ∫ τ, ω (σ * τ⁻¹) * F.formIntegrandOne (j + 1) W x
  (weylRatio j p q) (σ * weylElem j p * τ⁻¹) (σ * g) ∂F.floorMeasure j ∂F.floorMeasure j

/-- The form 𝓘_j(p, q; ω): κ_j times the integral against 𝖬 × 𝗆_j of the double integral
`Level.formIntegrand` for the kernels ⟨Wy, Wy'⟩, ⟨Wy, W(w_q⁻¹w_p y')⟩ and w_p. -/
def Level.floorForm ω := (F.headDensity j p q).toReal * ∫ z,
  F.formIntegrand j p q W z.1 ω z.2 ∂F.groupMeasure.prod (F.stackMeasure 0 j)

/-- The number 𝖥_j(x; ω): at the position x, the integral against 𝗆_j of the modulus of the
double integral `Level.formIntegrand` that defines the form 𝓘_j(p, q; ω). -/
def Level.formModulus ω := ∫⁻ g, ‖F.formIntegrand j p q W x ω g‖ₑ ∂F.stackMeasure 0 j

/-- The majorant 𝓘_j⁺(x): the integral against 𝗆_j of the double integral with moduli inside, a
product of two `Level.pivotModulus` terms, for the kernels ⟨Wy, Wy'⟩, ⟨Wy, W'(w_q⁻¹w_p y')⟩ and
w_p. -/
def Level.formMajorant := ∫⁻ g, F.pivotModulus j (translatePairing W W 1) g (g * x) *
  F.pivotModulus j (translatePairing W W' (weylRatio j p q)) ((weylElem j p)⁻¹ * g)
  ((weylElem j p)⁻¹ * g * x) ∂F.stackMeasure 0 j

/-- The number 𝖣_j(x) = Λ^{3·10⁶(ϱ+1)³} ∏_{a<j} fl_a(p_{a+1}⁻¹)² 𝖹₀(x) 𝖹'_j(x), the 𝖹 being
`Level.selfNorm` for the kernels ⟨Wy, Wy'⟩ and ⟨Wy, W'(w_q⁻¹w_p y')⟩. -/
def Gauge.selfNormProduct := (∏ a ∈ .range j, F.floorModulus a (p a)⁻¹) ^ 2 * Γ.globalConst ^ 3 *
  F.selfNorm 0 (translatePairing W W 1) x * F.selfNorm j (translatePairing W W' (weylRatio j p q)) x

attribute [local simp] mul_assoc div_eq_mul_inv formIntegrand formIntegrandOne
  Fin.prod_univ_castSucc floorModulus floorForm lintegral_prod lintegral_mconv_symm
  ENNReal.inv_mul_cancel_left ENNReal.mul_inv_cancel prod_range coe_weylRatio weylRatio_inv
variable {j p q W W' x} (hk : F.IsCut W) (hk' : IsBessel W' F.g⁻¹) (hj : j ≤ 𝔰.ϱ) (hp :
  Γ.IsHead j p) (hx : x ∈ F.positions)

/-- Let 𝖬 be Haar and k satisfy `Level.IsPairingKernel` at j ≤ ϱ. The 𝖬-integral of 𝖹_j(x) over the
positions x with (x−1)/g of size 1 is at most (ϱ+1) ∏_{l<ϱ}(fl_l c^{|ι|} Λ^{4600(ϱ+1)})
∬|k|², for θ_{ϱ+1} ∗ ⋯ ∗ θ₀ in both variables. -/
axiom Gauge.lintegral_selfNorm_le [F.groupMeasure.IsHaarMeasure] {k d c} (hK :
  F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ) (e : (∏ l ∈
  .range 𝔰.ϱ, Γ.floorConst l) * ∫⁻ g, ∫⁻ y, ‖k g y‖ₑ ^ 2 ∂F.upperMeasure 0 ∂F.upperMeasure 0 =
  c) : ∫⁻ x in Γ.positionsOfSize, F.selfNorm j k x ∂F.groupMeasure ≤ 𝔰.n * c

/-- The form is bounded by its modulus version: |𝓘_j(p, q; ω)| ≤ κ_j ∫ 𝖥_j(x; ω) d𝖬(x). -/
lemma Level.enorm_floorForm_le ω : ‖F.floorForm j p q W ω‖ₑ ≤ F.headDensity j p q * ∫⁻ x,
  F.formModulus j p q W x ω ∂F.groupMeasure := by
  grw [floorForm, enorm_mul, enorm_integral_le_lintegral_enorm, lintegral_prod_le, ← ofReal_norm]
  simp [formModulus]; grw [ofReal_toReal_le]

include hk

lemma Level.IsCut.isNear_of_ne_zero (h : W x ≠ 0) : F.IsNear j x := (hk.2 h).imp fun _ ↦
  .imp_left mem_unitriGroup_of_mem_besselU

/-- For a cut Bessel function W and a weight ω of modulus at most 1, at every x the quantity
𝖥_j(x; ω) (`Level.formModulus`) is at most the majorant 𝓘_j⁺(x) (`Level.formMajorant`) taken with W'
= W. -/
lemma Level.IsCut.formModulus_le_formMajorant {ω} (h : ∀ x, ‖ω x‖ ≤ 1) : F.formModulus j p q W x ω ≤
  F.formMajorant j p q W W x := lintegral_mono fun _ ↦ by
  delta formIntegrand pivotModulus
  repeat grw [enorm_integral_le_lintegral_enorm]
  grw [(ofReal_norm _).ge, norm_mul_le, h,
    ← lintegral_mul_const _ (hk.1.1.rec (by fun_prop [upperPairing]))]
  simp [lintegral_const_mul']

include Γ

/-- For W cut, W' Bessel of frequency 1/g and 𝗍 = w_q⁻¹w_p, the kernel (y, y') ↦ ⟨Wy, W'(𝗍y')⟩
satisfies `Level.IsPairingKernel` at floor j, with twisting element 𝗍. -/
lemma Gauge.isPairingKernel_translatePairing (hk' : P.IsBessel W' F.g⁻¹) j p q :
  F.IsPairingKernel j (translatePairing W W' (weylRatio j p q)) (weylRatio j p q) := by
  obtain ⟨⟨_, C, b⟩, _, _, b'⟩ := hk.1.1, hk'.1
  refine ⟨by fun_prop, @fun l u v a b g y ↦ .trans (integral_congr_ae
    ((ae_descConv_mem ae_floorMeasure_mem).mono fun σ c ↦ ?_)) (integral_const_mul ..),
    fun s a ↦ by simp [weylRatio, weylElem_mul_left_comm a], fun l ↦ ⟨_, ?_, fun g y ↦ by
    grw [← setLIntegral_eq_of_support_subset, (ofReal_norm _).ge, norm_inner_le_norm, b,
      le_abs_self C, b', setLIntegral_const,
      upperMeasure_isNear_le (Γ.floorMassLe_one · Γ.hasFibreBound_floorQuadric) l g, Γ.volume_le]
    exact fun _ _ ↦ hk.isNear_of_ne_zero (by aesop)⟩, Not.imp_symm fun n ↦ integral_eq_zero_of_ae
    ((ae_descConv_mem ae_floorMeasure_mem).mono fun _ a ↦ by simp [by_contra (n <|
    hk.isNear_of_ne_zero · |>.of_floorGroup_mul a)])⟩
  dsimp
  rw [(congrArg W (by simp)).trans (hk.law _ (unipotentBelow_le_besselU (conj_mem_unipotentBelow c
    (by grind : u ∈ _))) (σ * g)), (congrArg W' (by simp [weylRatio])).trans (hk'.law ((weylRatio j
    q p)⁻¹ * (σ * v * σ⁻¹) * _) (conj_mem_unitriangular (by simp) (unipotentBelow_le_besselU
    (conj_mem_unipotentBelow c (by grind)))) (weylRatio j p q * (σ * y)))]
  simp [mul_sub, ψ.map_sub_eq_div, ← inv_eq_conj, simpleRootSum,
    ← superdiag_conj_eq _ c, *, -besselFrame_castSucc, -mul_assoc]
  ring
  finiteness [Γ.one_le_c_and_ne_top.2]

/-- For a level F with a gauge and a cut Bessel function W, the function (x, y) ↦ ⟨W(x), W(y)⟩
is a kernel in the sense of `Level.IsPairingKernel` at floor j, with twisting element w = 1. -/
lemma Gauge.isPairingKernel_self j : F.IsPairingKernel j (translatePairing W
  W 1) 1 := by simpa [weylRatio] using Γ.isPairingKernel_translatePairing hk hk.1 j 1 1

variable [F.groupMeasure.IsHaarMeasure]
include hk' hj

/-- Let 𝖬 be Haar, W cut, W' Bessel, q a head of length j ≤ ϱ for Γ, 𝖭(W,W)𝖭(W,W') ≤ Θ², and
f² ≤ e²𝖣_j on a set S of positions with (x−1)/g of Γ'-size 1. Then κ_j∫_S f d𝖬 ≤ eΘ c^{|ι|ϱ}
∏_{l<ϱ}fl_l · Λ^{1.5·10⁶(ϱ+1)³+1} Λ'^{50000(ϱ+1)²}. -/
lemma Gauge.lintegral_positions_le (hq : Γ.IsHead j q) {Θ S e} {f : _ → _} (hΘ :
  F.pairingNorm W W * F.pairingNorm W W' ≤ Θ ^ 2)
  (hS : S ⊆ Γ'.positionsOfSize) (h : ∀ x ∈ S, f x ^ 2 ≤ e ^ 2 * selfNormProduct j p q W W' x Γ) :
  F.headDensity j p q * ∫⁻ x in S, f x ∂F.groupMeasure ≤ (e * ∏ l ∈ range 𝔰.ϱ, F.floorModulus l) *
  P.c ^ (card ι * 𝔰.ϱ) * Γ.Λ ^ (1500000 * 𝔰.n ^ 3) * Γ'.Λ ^ (50000 * 𝔰.n ^ 2) * Θ * Γ.Λ := by
  obtain ⟨k, k', _, _⟩ := Γ.isPairingKernel_self hk _, Γ.isPairingKernel_translatePairing hk hk' ..,
    hk.stronglyMeasurable, hk'.stronglyMeasurable
  grw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, mul_pow, mul_pow, ← hΘ, ← Γ.md_le 2 _
    (Γ.mem_ofSize_mono (hq j .refl)), setLIntegral_mono _ fun x m ↦ (le_rpow_inv_iff two_pos).2
    (mod_cast h x m), lintegral_mono_set hS, sq_lintegral_le _ _ fun x ↦ by exact
    ((rpow_inv_natCast_pow two_ne_zero _).trans_le (mul_assoc ..).ge), lintegral_const_mul,
    lintegral_const_mul, Γ'.lintegral_selfNorm_le k zero_le rfl, Γ'.lintegral_selfNorm_le k'
    hj congr(_ * ∫⁻ g, $(lintegral_weylRatio_mul (Φ := (‖⟪W g, W' ·⟫_ℂ‖ₑ ^ 2)) hj ?_) ∂_),
    lintegral_const_mul, 𝔰.n.lt_two_pow_self] <;> try fun_prop [selfNormProduct, selfNorm]
  simp [Level.pairingNorm, -md_inv]; grw [Γ'.two_le_and_pairs_le.1, ← ge_iff_le]; ring_nf
  simp_rw [mul_assoc]; gcongr <;> simp [headDensity, ← map_mul, ← prod_pow, ← prod_mul_distrib,
    ← map_pow, pow_right_comm _ _ 2, ← Finset.prod_inv_distrib, ← rpow_two, -md_inv, -rpow_ofNat]
  convert le_rfl; norm_cast; apply Additive.ofMul.injective; simp; match_scalars <;> grind

include hp hx

/-- Let 𝖬 be Haar, W cut, W' Bessel and zero off points near at j ≤ ϱ, p a head, x a position,
floor j of mass ≤ V, V ≥ 1. Then 𝓘_j⁺(x)² ≤ σ^s V² 𝖣_j(x), provided σ ≥ 1 or ⟨Wy, W(yx)⟩ ≠ 0
with w_p⁻¹y, w_q⁻¹yx near at j forces vol 𝔤_a(y, yx) ≤ σ for some j < a ≤ ϱ. -/
axiom Gauge.formMajorant_sq_le
    {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureTheory.MeasureSpace A] [P : Place A] {ι : Type} [Fintype ι] {m : ℕ} {𝔰 : Shape} {j : ℕ} {T : Shape.Form 𝔰 A} [IsHermUnit (Shape.Form.splitGram T)] {F : _root_.Level ι T m} {p : ℕ → Aˣ} {q : ℕ → Aˣ} {I : Type} [Fintype I] {W : ↥(Shape.Form.G T) → EuclideanSpace ℂ I} {W' : ↥(Shape.Form.G T) → EuclideanSpace ℂ I} {x : ↥(Shape.Form.G T)} (Γ : Gauge F) (hk : Level.IsCut (ι := ι) (m := m) (F := F) W) (hk' : Place.IsBessel W' (Level.g F)⁻¹) (hj : j ≤ Shape.ϱ 𝔰) (hp : Size.IsHead (𝔰 := 𝔰) (T := T) (S := Gauge.toSize Γ) j p) (hx : x ∈ Level.positions F) [MeasureTheory.Measure.IsHaarMeasure (Level.groupMeasure F)] {σ : ENNReal} {V : ENNReal} (v : Level.FloorMassLe F j V 1) (u : 1 ≤ V) (n : ∀ {y : ↥(Shape.Form.G T)}, W' y ≠ 0 → Level.IsNear F j y) (c : σ < 1 → ∀ (y : ↥(Shape.Form.G T)), Inner.inner ℂ (W y) (W (y * x)) ≠ 0 → Level.IsNear F j ((weylElem j p)⁻¹ * y) → Level.IsNear F j ((weylElem j q)⁻¹ * (y * x)) → ∃ (a : Fin (Shape.ϱ 𝔰)), j ≤ (↑a : ℕ) ∧ (MeasureTheory.MeasureSpace.volume : Set A → ENNReal) (Level.floorValues F a y x) ≤ σ) :
  F.formMajorant j p q W W' x ^ 2 ≤ σ ^ F.volumeExponent * V ^ 2 * Γ.selfNormProduct j p q W W' x

omit hk'

