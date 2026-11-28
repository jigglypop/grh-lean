import Lib.GaloisRep.BaseChange.UnitaryRoots

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: An adelic polynomial root of the norm can be corrected to a rational one. Splitting data
for the Weil representation pass to suitably unramified CM extensions. -/
seal Finset.univ Finset.sum Finset.prod

attribute [-simp] Subtype.forall multiplicity_eq_one_of_not_finiteMultiplicity

open NumberField Matrix Polynomial UniqueFactorizationMonoid AdjoinRoot MulAction Function
  Norms.L2Operator Algebra AlgEquiv MulDistribMulAction Ideal ComplexConjugate Ring

open WithZero Valued IsDedekindDomain HeightOneSpectrum FiniteMultiplicity Finset WeilData RingHom

attribute [local simp] prime of_prime_left differentIdeal_ne_bot im_pos

/-- If E carries Weil data, so does every stably unramified CM extension L with compatible CM
type such that no place v = v̄ of L divides the relative different. -/
lemma nonempty_weilData_of_unramified {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMOver E L] [WeilData E] [StablyUnram L]
  (hu : ∀ v : FinPlace L, star v = v → ¬v.1 ∣ differentIdeal (𝓞 E) _) : Nonempty (WeilData L) := by
  obtain ⟨⟨_, -, -, g, -, _, H⟩, ⟨⟩, _⟩ :=
    @exists_reduction_and_idele_generator L _ _ (differentIdeal ℤ _) (by simp),
    exists_wellFoundedLT (FinPlace L), (by simpa [RingHom.ext_iff] using h.2 <| Φ ·)
  let i := algebraMap E L
  let s := principalIdele (.map i.1 (.mk0 j j_ne_zero)) * g
  have ⟨β, _⟩ := exists_idele_eq_uniformizer_zpow (fun u ↦
    (ite (u < star u) 1 0 - (v (s.1 u)).log) / 2) ((finite_idele_val_ne_one s).subset (by aesop))
  refine have : SplittingChar L := ⟨⟨υ.1.comp ⟨_, .units_map (.prodMap (.pi (∏ u with u.comap i = ·,
    Pi.evalMonoidHom _ u)) (adeleNorm ..)) (by simp [MonoidHom.pi]; and_intros <;> fun_prop)⟩,
    fun _ ⟨x, e⟩ ↦ υ.2 _ ⟨norm E x, ?_⟩⟩, fun _ _ ↦ by
    erw [υ_unit] <;> simp_all [prod_fiberwise, adeleNorm_mem_Ohat, Submonoid.mem_units_iff], fun _ ↦
    congr(υ.1 $(by bound)).trans (υ_star _)⟩; ⟨⟨i j, by simp [← map_star_CM], by aesop, β,
    fun u ↦ ?_, by simpa [map_ofNat] using map_isIntegral_int i isIntegral_traceOne,
      exists_eq_principalIdele_mul_norm.2.2⟩⟩
  ext w <;> simp [← e]
  algebraize [Φ w]
  erw [norm_eq_prod_embeddings]
  refine' prod_bij' (fun σ _ ↦ .mk σ) (fun u _ ↦ ⟨Φ u, _⟩) .. <;>
    simp [algebraMap_toAlgebra, i, ← (h.2 _).2] <;> aesop
  let w := FinPlace.below E u
  rcases valuation_star u (i j), self_dual w ▸ log_exp _, (H (star ↑g⁻¹)).1 (forall_ψf_mul_eq_one.1
    (by simp_all [↓ψf_star (_ * _), mem_Ô, forall_ψf_mul_eq_one.2 ∘ (H _).2])),
    self_dual w ▸ exp_ne_zero,
    differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 E) (𝓞 L) ▸ emultiplicity_mul u.prime
  rw [← exp_log (x := v _), exp_inj] <;> simp_all [s, i, ← w.valuation_liesOver L, mem_Ô,
    ← map_star_CM, v_inv, ← log_le_log, emultiplicity_eq_multiplicity, irreducible,
    emultiplicity_map_eq_ramificationIdx'_mul (v := w.1), ← eq_sub_iff_add_eq, ne_bot,
    w.1.ramificationIdx'_eq_ramificationIdx _ w.ne_bot]
  norm_cast at *
  grind [multiplicity_eq_zero_of_not_dvd, star_star, below_star,
    @congrArg _ _ (star w) w (v <| α.1 ·)]
