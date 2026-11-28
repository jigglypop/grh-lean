import Lib.Adelic.CuspForms.ClassReps
import Lib.GaloisRep.Main.SplitPlaceCount

/-! Known result: Density of algebraic vectors, congruences to supercuspidal types, and limits of
eigensystems. For definite unitary groups, a form is an l-adic uniform limit of forms with very
different weight gaps at some embeddings and a prescribed character on the level, such as a wild
type. There is no completed cohomology here, and there are no congruences modulo powers of l.
Source: M. Emerton, V. Paškūnas, On the density of supercuspidal points of fixed regular weight, J.
Éc. polytech. Math. 7 (2020); J. Fintzen, S. W. Shin, Congruences of algebraic automorphic forms and
supercuspidal representations, Camb. J. Math. 9 (2021); Kaplansky, Proc. AMS 1 (1950).

Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form). The form
here is for scalar-valued functions on a compact space over an ultrametric normed field. A
continuous function that agrees with some member of a subspace on each level set of the subspace's
multipliers lies in the closure of the subspace. Source: Dieudonné 1944; Kaplansky, The Weierstrass
theorem in fields with valuations (1950); module form as in Prolla, Approximation of Vector Valued
Functions (1977) and Topics in Functional Analysis over Valued Division Rings (1982).

This file: Ultrametric Stone-Weierstrass for modules; density of matrix coefficients of lacunary
weights. The l-adic model of an algebraic modular form: weight moved to l. Chebotarev uniqueness: a
Hecke system determines the trace of attached representations. A form is an l-adic uniform limit of
typed forms with free weights. -/

noncomputable section

attribute [-instance] Finite.of_subsingleton

open Module Finset IsUltrametricDist Matrix MvPolynomial Submodule Fintype ContinuousMap Classical
variable {X k : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [NormedField k]
  [IsUltrametricDist k]

attribute [local simp] hom_bind₁ RingHom.map_det Finsupp.weight_eq_sum Finsupp.degree_eq_sum
  closedBall_openAddSubgroup minor

open RingHomClass IntermediateField Polynomial Filter Topology Metric Units
variable {E n : Type} [Field E] [CMType E] [Fintype n] {l} [Fact l.Prime] [PadicIso l] (κ κ' :
  Weight E)

/-- The homomorphism sending g to the family, over infinite places v, of its component at the
place induced by x ↦ ιΦ_v(x̄), read in GL_n(Q̄_l). -/
@[simps! -isSimp toFun] def padicComponents := (⟨.pi fun v ↦ (GeneralLinearGroup.map
  (exists_placeOfEmb_extension (weightEmbedding (toRingHom ιℓ) v)).choose).comp (Gf.atPlace _),
  continuous_pi fun _ ↦
  (continuous_adeleExtension _).generalLinearGroup_map.continuousOn.domRestrict⟩ : Gf E n →ₜ* _)

variable {ℓ} [ThePrime ℓ] {E n : _} {H} [Field E] [EmbeddedNumberField E] [Fintype n] [Group H]
  [TopologicalSpace H] {P : FinPlace E → _} {j} {ρ : H →* GL n (PadicAlgCl ℓ)}

lemma norm_eq_one_of_continuous [CompactSpace H] {ψ : H →* (PadicAlgCl ℓ)ˣ} (h : Continuous ψ)
    g : ‖(ψ g).1‖ = 1 := have ⟨a, b⟩ := (continuous_val.comp h).norm.exists_forall_ge (by simp)
  by simpa [field, antisymm_iff] using max_le (b (a * g)) (b (a / g))

/-- For polynomials D, R over the algebraic closure of ℚ_ℓ with R monic, if all coefficients of
DR have absolute value at most η, then so do all coefficients of D. -/
lemma norm_coeff_le_of_mul_monic {D R : (PadicAlgCl ℓ)[X]} {η} (hR : R.Monic) (h :
  ∀ i, ‖(D * R).coeff i‖ ≤ η)
  i : ‖D.coeff i‖ ≤ η := by simpa [hR] using (mul_le_mul (le_supNorm ..) (R.le_supNorm
  R.natDegree) (by simp) D.supNorm_nonneg).trans (D.gaussNorm_mul (v := NormedField.toAbsoluteValue
  _) isNonarchimedean_norm one_pos R ▸ (supNorm_eq_iSup _).trans_le (ciSup_le h))

/-- If ρ is attached to the family of polynomials P_w, then for every x, ιP_w converges
coefficientwise to det(X − ρ(x)) along most Frobenii (w, A, s) with s tending to j(x). -/
lemma Attached.tendsto_charpoly_coeff [PadicIso ℓ] (h : Attached P ρ j) x i :
  Tendsto (ιℓ <| P ·.w |>.coeff i) (mostFrobeniiAt E (j x)) (𝓝 ((ρ x).1.charpoly.coeff i)) :=
  nhds_basis_closedBall.tendsto_right_iff.2 fun η
  p ↦ mem_inf_of_inter (h.2.2.2 η p) (Filter.map_comap_le
  (h.2.2.1.image_mem_nhds ((((MvPolynomial.continuous_eval _).comp (h.rec (by fun_prop))).congr fun
  x ↦ charpoly.univ_coeff_eval₂Hom n _ (ρ x).1.uncurry i).tendsto x (closedBall_mem_nhds _ p))))
  fun y ⟨b, z, u, v⟩ ↦ closedBall_eq_of_mem u ▸ by simpa [dist_eq_norm'] using! b _ v i

/-- Two representations of the same size attached to the same system P, of groups mapping to the
Galois group by j and j', have equal traces at x and y whenever j(x) = j'(y). -/
lemma Attached.trace_eq [PadicIso ℓ] {G} [Group G] [TopologicalSpace G] {j'} {σ : G →* GL n
    _} (h : Attached P ρ j) (h' : Attached P σ j') x {y} (e : j x = j' y) : (ρ x).1.trace =
  (σ y).1.trace := by simp [Polynomial.ext (tendsto_nhds_unique (h.tendsto_charpoly_coeff ..) <|
  e ▸ h'.tendsto_charpoly_coeff y ·), trace_eq_sum_roots_charpoly]

open NumberField IsCMField Kronecker Set RingHom
variable {E : Type} [Field E] [CMType E] {N} {l : _} [Fact l.Prime] [PadicIso l] (κ : _) (w :
  FinPlace E) (hw : _ ≠ w) (g : GL (Fin N) (LocField w))

attribute [local fun_prop] Continuous.if_const

attribute [local simp] mulIndicator

