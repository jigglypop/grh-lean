import Lib.GaloisRep.Pseudocharacter.FibreSum
import Lib.PadicHodge.Crystalline.GoodCriterion

/-! Part of: Characters with finite image on inertia are potentially crystalline of weight 0 (known
result; see Lib.PadicHodge.Characters.LocalCharacters).

Set-up used by: Characters with finite image on inertia are potentially crystalline of weight 0.

This file: Algebra lemma: killing polynomials in all positive degrees give one in degree zero.
Finite type, weights, killing polynomials pass to retracts and along open embeddings. Twisting by a
character keeps goodness, shifts weights, rescales killing polynomials. Potentially unramified
characters are potentially crystalline, with jumps and Frobenius; Lang for GL_1. -/
seal Finset.univ Finset.sum Finset.prod

open Polynomial Finset Ideal Quotient PiTensorProduct Matrix Topology Multiset

/-- Let S, T in a ring A commute with the image of a field K, and α_i, a_i ∈ K with a_i ≠ 0. If
∏(T − a_i) = 0 and ∏(ST^k − α_i a_i^k) = 0 for all k ≥ 1, then ∏(S − α_i) = 0. -/
lemma eval₂_eq_zero_of_pos_pow {K A n} [Field K] [Ring A] {g : K →+* A} {α a : Fin n → K}
    (S T : Subring.centralizer (.range g)) (u : (∏ i, (X - C (a i))).eval₂ g T = 0) (o : ∀ i,
    a i ≠ 0) (h : ∀ k > 0, (∏ i, (X - C (α i * a i ^ k))).eval₂ g (S.1 * T ^ k) = 0) :
    (∏ i, (X - C (α i))).eval₂ g S = 0 := by
  let Z := Subring.centralizer (.range g)
  let := (g.codRestrict Z ?_).toAlgebra' ?_
  norm_cast at *
  simp_all [↓← show ∀ P (x : Z), aeval x P = eval₂ g x P from (hom_eval₂ · _ Z.subtype)]
  set q := ∏ i, (X - C (a i))
  obtain ⟨y, _⟩ := (((isUnit_of_dvd_unit (map_dvd (mk (span {q})) q.X_dvd_sub_C) (by simp [q, o,
    IsUnit.map, Finset.prod_eq_zero_iff, coeff_zero_prod, -map_prod])).map (Pi.constRingHom (Fin n)
    _)).map (tprodMonoidHom K)).mem_nonZeroDivisors, (monic_prod_X_sub_C a univ).finite_quotient
  let ⟨p, m, z⟩ := (IsAlgebraic.of_finite K _).exists_nonzero_coeff_and_aeval_eq_zero y
  simp_rw [aeval_eq_sum_range, ← map_pow] at z
  apply_fun lift (.mkPiAlgebraFin ..) ∘ₗ PiTensorProduct.map fun i ↦ .coprod .id (Algebra.linearMap
    K Z) ∘ₗ .mulLeft K (S, -α i) ∘ₗ AlgHom.toLinearMap ⟨lift _ (aeval (T, a i)).1 (by simp [*, q,
    mem_span_singleton', aeval_prod_apply, eval_prod, Finset.prod_eq_zero (mem_univ i)]),
    aeval_C _⟩ at z
  simp_all [sum_range_succ', ← List.prod_ofFn, map_list_prod, Function.comp_def, sub_eq_add_neg]
  all_goals simp_all [Z, Subring.mem_centralizer_iff, ← map_mul, mul_comm, Subtype.ext_iff]

/-- Suppose r'(g)P = P r(φg) for g in a neighbourhood S of 1, P'P = 1, and the open embedding φ
is conjugation by c ∈ Aut Ω. Then finite type, killing polynomials on S, and (if PP' = 1)
jumps pass from r' at c⁻¹A to r at A. -/
lemma local_clauses_of_retract {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E E' m m'} [Fintype m] [Fintype m']
  {P : Matrix m' m (PadicAlgCl ℓ)} {P' : Matrix m m' (PadicAlgCl ℓ)} [Field E] [Algebra E Ω]
  [Field E'] [EmbeddedNumberField E'] {r : GalRep ℓ E m} {r' : _ →* GL m' _} {A} (c :
  Ω ≃+* Ω) i (hi : ∀ x, c (algebraMap E' Ω (i x)) = algebraMap E Ω x) {φ : _ →* Gal(Ω/E)} (hφ :
  ∀ g x, φ g (c x) = c (g x)) (he : IsOpenEmbedding φ) {S} (hS : S ∈ 𝓝 1) (h : ∀ g ∈ S,
  (r' g).1 * P = P * (r (φ g)).1) (q : P' * P = 1) : let A' := A.comap c; (IsFiniteTypeAt r' A' →
    IsFiniteTypeAt r A) ∧ (P * P' = 1 → ∀ {R J}, JumpsRelAt r' A' R (J <| ·.comp i) →
    JumpsRelAt r A R J) ∧ ∀ s ∈ S, ∀ {Q}, PolyKillsAt r' A' s Q → PolyKillsAt r A (φ s) Q := by
  have hD {g} : φ g ∈ decompGroup _ A ↔ g ∈ decompGroup _ (A.comap c : ClosurePlace) := by
    simpa [↓mem_decompGroup_iff, ← hφ] using (reindex_equiv c).1
  simp [IsFiniteTypeAt, PolyKillsAt, isEquiv_comap.eq_one_iff_eq_one]
  have M := by simpa [ext_iff_mulVec, ← mulVec_mulVec] using (h · · |>.symm)
  have I x (h : Unit → P.toLin'.restrictScalars ℤ_[ℓ] x = 0) := by
    simpa [q] using congr(P' *ᵥ $(h ()))
  use fun G H ↦ ⟨fun v ↦ map_one φ ▸ he.map_nhds_eq _ ▸ (G v).mp (.mono hS fun g b a d ↦ by
    simpa [← P'.mul_assoc, q, a (d.imp hD.1 (by simp_all [← hφ, val_comap_lt_one]))] using
    congr(P' * $(h g b)).symm), @fun a ↦ ?_⟩, fun p R J H a γ τ t ↦ ?_, fun s hs Q G H ↦
    ⟨fun v ↦ by simpa [*, ← P'.mul_assoc] using congr(P' * $(aeval_semiconj (h s hs).symm Q)),
    @fun a b k d ↦ ?_⟩ <;> (
    obtain @⟨a, e, ⟨⟨⟩, k⟩, u⟩ := a
    have l : InducesPlace E' _ (e.comp c) (a.toGp.comp (φ.restrict fun _ ↦ hD.2)) :=
      (exists_inducesPlace _ _ (by rfl)).rec fun J l ↦ (J.ext fun g ↦ eq_of_smul_eq_smul
      ((denseRange_emb_padicAlgCl (e.comp c)).eq (by simpa [k, ← hφ] using! l.1.2 g))).subst l
    let J := OverGp.mk _ ⟨l.2.1.2⟩
    obtain ⟨H, n, o⟩ := @H ⟨_, l⟩, map_nearOne _ u.1.1.2 J.2,
      (nearOne_eq_nhds_one l.2.1 ▸ continuousAt_subtype_val.eventually_mem hS).mono (M ·)
    try simp [IsPotCrys, IsKilledBy, linearFrob, Dpcris, ← n, ← isAdmissible_comp_iff _ J.2])
  exact .of_jointly_injective le_rfl (by tauto) _ (by tauto) I
  convert H t
  aesop
  exacts [by rw! [jump, hodgeTateMaps, ← n]; exact (jump_baseChange (φ := 1) (ρ :=
    decompRep (r.comp φ) _) _ _ _
    (symm ∘' (Pi.basisFun ..).map_apply (toLin'OfInv q p)) o).symm, IsKilledBy.of_jointly_injective
    ‹_› _ (by tauto) I le_rfl (fun _ ↦ @H (hD.1 b) _ d) Q.map_id (by simp)]

/-- For r' = μ ⊗ r at A: finite type and unramified (crystalline above ℓ) pass from r and μ to
r', and the jump of μ shifts the jumps. If X − c kills s on μ and Q(cX) on r, then Q kills s
on r'. -/
lemma local_clauses_twist {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E m} [Field E] [Algebra E Ω] [Fintype m]
  {r r' : GalRep ℓ E m} A {μ} (h : ∀ g, (r' g).1 = (μ g).1 • (r g).1) : let ν :=
    ((GeneralLinearGroup.scalar (Fin 1)).comp μ); (IsFiniteTypeAt r A → IsFiniteTypeAt ν A →
    IsFiniteTypeAt r' A) ∧ (IsGoodAt r A → IsGoodAt ν A → IsGoodAt r' A) ∧ (∀ {R J} {u : _ → ℤ},
    JumpsRelAt r A R J → HasJumpsAt ν A ({u ·}) → JumpsRelAt r' A R fun τ ↦ (J τ).map (· + u τ)) ∧
    ∀ {s Q c}, PolyKillsAt r A s (Q.comp (C c * X)) → PolyKillsAt ν A s (X - C c) →
    PolyKillsAt r' A s Q := let B := (Algebra.lsmul ..).toLinearMap ∘ₗ .proj 0
  have K := by simp [h, B, mul_comm]
  have H {j F} := (IsAdmissible.of_bilinear (𝒥 := j) (F := F) B K · · (⟨1 ⊗ₜ ·, by simp [B]⟩))
  ⟨fun ⟨a, c⟩ ⟨b, e⟩ ↦ ⟨fun l ↦ (a l).mp ((b l).mp (by simp_all [GeneralLinearGroup.ext_iff])), H e
  c⟩, fun ⟨_, c⟩ ⟨_, e⟩ ↦ ⟨by simp_all [GeneralLinearGroup.ext_iff], H e c⟩, fun a b i γ τ t v ↦ by
    obtain ⟨f, ⟨x, hx⟩, h, -⟩ := by simpa [jump, finrank_eq_one_iff', DFunLike.ext_iff] using
      (@b i _ _ t _ ▸ count_singleton_self _ :)
    rw [← sub_add_cancel v, count_map_eq_count' _ _ (add_left_injective _), jump_twist_of_period _
      hx ((h x).mp _)] <;> aesop, fun ⟨a, a'⟩ ⟨b, b'⟩ ↦ ⟨by simp_all [funext_iff, algebraMap,
    aeval_comp, Algebra.smul_def], fun w ↦ match a' w, b' w with | ⟨a, p⟩, ⟨f, q⟩ => ⟨H f a, by
    have := congr($(linearFrob_baseChangePairing a w f _ K (H f a)) (1 ⊗ₜ 1)).symm
    convert (hom_eval₂ _ C (eval₂RingHom' _ _ (commute_coefEnd_linearFrob a w)) _).symm.trans p <;>
      clear * - B q this <;> simp_all [DFunLike.ext_iff, B, Lift.baseChangePairing]; tauto⟩⟩⟩

open Filter Function Algebra TensorProduct Module Multiplicative IsScalarTower Subgroup LinearMap
  IsAdicComplete PadicComplex
variable {p} [ThePrime p] {Γ T} [Group Γ] [TopologicalSpace Γ] [CommRing T] [Algebra ℤ_[p] T]
  [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

attribute [local simp] smul_tmul' Finset.smul_sum pow_mul frobEnd smul_sub

attribute [local simp ←] tmul_sub mul_assoc

noncomputable instance : MulSemiringAction FrobGal (Ainf ⊗[ℤ_[p]] T) :=
  ⟨by simp [TensorProduct.one_def],
  fun m ↦ (Algebra.TensorProduct.map (MulSemiringAction.toAlgHom ℤ_[p] _ m) (.id _ T)).map_mul⟩

