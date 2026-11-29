import Lib.CM.Sigma.SigmaFunction

/-! Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Valuations of theta values at torsion points, sup norm, boundedness, peak-shifting
defects. Orthogonality of translates of theta functions; stable integral lattices are
proportional. -/

open Complex Filter Module NNReal QuotientAddGroup Set Submodule thetaSpace ZSpan

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} {v : Valuation ℂ ℝ≥0} {B B' :
  LatticeForm L} (B : LatticeForm L)

/-- The ℤ-submodule of the vectors a of V with na in L for some n ≠ 0: the preimage in V of the
torsion subgroup of V/L. -/
def torsionPoints (L : Submodule ℤ V) := ((torsion' ℤ _ (nonZeroDivisors ℕ)).comap L.mkQ).copy
    {a | ∃ n ≠ 0, n • a ∈ L} (by simp [← Quotient.mk_smul])

/-- (L, B, χ) is an Appell–Humbert datum with positive Riemann form, and χ has finite order on
L: χⁿ = 1 there for some n ≠ 0. -/
structure IsAmpleType (χ) extends isAppellHumbert : IsAppellHumbert B χ, isPosRiemann :
  IsPosRiemann B where finite_order : ∃ n ≠ 0, ∀ l ∈ L, χ l ^ n = 1

variable (v)

/-- The size of f at a vector x torsion modulo L: the valuation v of the value at 0 of the
translate `RealComplexForm.thetaShift` of f by x. -/
noncomputable def LatticeForm.sizeAt f (x : torsionPoints L) := v (B.thetaShift x f 0)

/-- The norm ‖f‖: the supremum of the size `LatticeForm.sizeAt` of f over all vectors torsion modulo
L. -/
noncomputable abbrev LatticeForm.thetaNorm (B : LatticeForm L) v f := iSup (B.sizeAt v f)

/-- The sizes of degree B: the functions `LatticeForm.sizeAt` of theta functions f for B and some
multiplier χ satisfying `IsAmpleType`. -/
inductive LatticeForm.sizes : Set (torsionPoints L → ℝ≥0) | of_mem_thetaSpace {χ f} :
  IsAmpleType B χ → f ∈ B.thetaSpace χ → sizes (B.sizeAt v f)

/-- Good reduction of V/L at v: for all polarisations B, C and twisted theta functions f, g of these
degrees, the sup norm of fg is the product of the norms. -/
def HasMultiplicativeNorm L := ∀ ⦃B C : @LatticeForm V _ L⦄ ⦃φ ψ⦄, φ ∈ B.sizes v → ψ ∈ C.sizes v →
  iSup (φ * ψ) = iSup φ * iSup ψ

/-- The conditions of `IsAmpleType`, with NL^∨ ⊆ L for some natural N with v(N) = 1, r > 1 with
v(r) = 1, and multiplicative sup norm (`HasMultiplicativeNorm`). -/
structure HasGoodReduction (χ) (v : Valuation ℂ ℝ≥0) (r : ℕ) extends IsAmpleType B χ where
  dual_torsion : ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ B.dualLattice, N • a ∈ L
  val_eq_one : v r = 1
  one_lt : 1 < r
  hasMultiplicativeNorm : HasMultiplicativeNorm v L

/-- The torsion vector w has defect at most C in degree B: every size φ of degree B satisfies
φ(y)² ≤ C sup_x φ(x) φ(x + w) for all y. -/
def LatticeForm.HasShiftBound w C := ∀ φ ∈ B.sizes v, ∀ y, φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ : V → ℂ} {g : V → ℂ}
  {φ : SubmoduleElem (torsionPoints L) → NNReal} {ψ : SubmoduleElem (torsionPoints L) → NNReal}
  {C : NNReal} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

@[simp] lemma sizeAt_mul : (B + B').sizeAt v (f * g) =
  B.sizeAt v f * B'.sizeAt v g := by ext; simp [LatticeForm.sizeAt]

lemma sizeAt_pow : (n • B).sizeAt v (f ^ n) = B.sizeAt v f ^ n := by ext; simp [LatticeForm.sizeAt]

lemma valuation_eq_one_of_pow_eq_one {ζ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
  v ζ = 1 := by simpa [hn] using congr(v $h)

lemma IsAppellHumbert.valuation_exp_riemannForm (hB : IsAppellHumbert B χ) : ∀ a b :
  torsionPoints L, v (exp (Real.pi * I * B.riemannForm a b)) = 1
  | ⟨_, _, _, h⟩, ⟨_, _, _, k⟩ =>
    valuation_eq_one_of_pow_eq_one (by aesop) (hB.exp_riemannForm_pow_eq_one h k)

lemma IsAppellHumbert.sizeAt_thetaShift (hB : IsAppellHumbert B χ) (w x : torsionPoints L) :
    B.sizeAt v (B.thetaShift w f) x = B.sizeAt v f (x + w) := by simp [LatticeForm.sizeAt,
  hB.thetaShift_thetaShift, hB.valuation_exp_riemannForm]

lemma factorsThrough_mkQ_of_mem_sizes : φ ∈ B.sizes v → Function.FactorsThrough φ (L.mkQ ·)
  | ⟨⟨A, _, n, o, c⟩, T⟩, x, y, h => add_sub_cancel y x ▸ A.sizeAt_thetaShift .. ▸ by
    simp [thetaShift_of_mem T, valuation_eq_one_of_pow_eq_one o, c, LatticeForm.sizeAt,
      SModEq.sub_mem.1 h]

variable [IsFullRankLattice L]

lemma finite_range_nsmul_torsion {α} {p : torsionPoints L → α} (hn : n ≠ 0) (h : p.FactorsThrough
  (L.mkQ ·)) : (range fun x : L.comap (n • (torsionPoints L).subtype) ↦ p x).Finite := .subset
  (.image _ (finite_of_fg_torsion (L.map (L.mkQ ∘ₗ ((n⁻¹ : ℂ) • 1))) fun ⟨_, l, k, rfl⟩ ↦
  ⟨⟨n, by simpa⟩, by simpa [← Quotient.mk_smul, ← smul_assoc, *]⟩)) (range_subset_iff.2
  (⟨_, ⟨_, ·.2, by simp [← Nat.cast_smul_eq_nsmul ℂ, *]⟩, h.extend_apply (p ∘ 0) _⟩))

/-- For a full lattice L in a finite-dimensional complex space V and an ℝ≥0-valued valuation v
on ℂ, every size φ of degree B is bounded above on the torsion points of V/L. -/
lemma bddAbove_of_mem_sizes : φ ∈ B.sizes v → BddAbove (range φ) :=
  fun (.of_mem_thetaSpace (f := g) G@⟨A, s, n, _⟩ T@⟨_, _⟩) ↦ by
  obtain ⟨Q, _⟩ := A.nsmul (4 * n), s.nsmul (by lia : 4 * n ≠ 0)
  obtain ⟨⟨N, p, k⟩, t, ht, c, H⟩ := Q.exists_nsmul_mem_of_mem_dualLattice,
    (mem_span_image_iff_exists_fun ℂ).1 ((eq_or_ne g 0).elim (by simp_all) fun h ↦
    Q.thetaSpace_le_of_thetaShift_mem ⟨by fun_prop, by
    simp_all [mul_pow, pow_mul', ofNat_smul_eq_nsmul, nsmul_mem, ← exp_nsmul]; grind⟩
    (pow_ne_zero n ((MulAction.surjective₀
    (two_ne_zero' ℂ)).injective_comp_right.ne h)) _ (image_subset_iff.1 subset_span) (pow T _))
  use 1 ⊔ iSup (v ∘ c), fun _ ⟨⟨x, m, q, o⟩, j⟩ ↦ j ▸ (fun b ↦ (b ⟨_, by
    simp [*, mul_smul, nsmul_mem]⟩).trans (le_max_iff.2 ((le_or_gt ..).imp_right fun h ↦
    (mul_le_mul_iff_right₀ (pow_pos h.pos n)).1 ((pow_le_pow_right₀ h.le (by omega : n < 4 * n)
    ).trans ((iSup_pow ..).trans_le (ciSup_le' fun z ↦ (sizeAt_pow.ge _).trans ?_))))))
    (le_ciSup (finite_range_nsmul_torsion (mul_ne_zero p q) (factorsThrough_mkQ_of_mem_sizes ⟨G,
    T⟩)).bddAbove)
  grw [← H, LatticeForm.sizeAt, map_sum, Finset.sum_apply, v.map_sum_le fun i _ ↦
    (fun K ↦ ?_) (k _ (ht i.2))]
  grw [← map_smul, ← LatticeForm.sizeAt, Q.sizeAt_thetaShift ⟨_, N, p, K⟩, ← Finite.le_ciSup _ i,
    ← b (2 • (z + ⟨⟨_, N, p, K⟩, by simp [mul_nsmul, nsmul_mem K]⟩))]
  simp [LatticeForm.sizeAt, thetaShift, ↓two_smul, mul_pow, ← map_pow, ← exp_nsmul]; ring; rfl

variable {B : LatticeForm L} {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B]

/-- Let B be positive, a_s (s ∈ T finite) dual lattice points that each dual translation
permutes modulo L, and h = ⌊√[L^∨ : L]⌋. Theta functions f, g satisfy h·Σ_s
(U_{−a_s}g)(z)·(U_{a_s}f)(w) = |T|·f(z)g(w), with U = `RealComplexForm.thetaShift`.

Known result: Schur orthogonality for the theta group of a polarised complex torus. -/
lemma IsAppellHumbert.sum_shift_mul_shift T [Fintype T] (a : T → B.dualLattice) (ha : ∀ t, ∃ e :
  T ≃ T, ∀ s, (t + a s - a (e s)).1 ∈ L) (f g : B.thetaSpace χ) z w :
  (L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt * ∑ s, B.thetaShift
  (-a s) g z * B.thetaShift (a s) f w = Fintype.card T * f.1 z * g.1 w := by
  have i s := by simpa using (hB.thetaShift_thetaShift (-s) s (f := ·))
  obtain ⟨⟨-, r, p⟩, c, E⟩ := hB.finrank_sq_eq_relIndex,
    schur_lemma (Q := ∑ s, (LinearMap.domRestrict (LinearMap.proj z ∘ₗ B.thetaShift (-a s))
    _).smulRight (thetaShiftEnd (a s) f)) fun t ↦ LinearMap.ext fun x ↦ (ha t).elim fun e j ↦ by
    simpa [Subtype.ext_iff] using Fintype.sum_equiv e _ _ fun s ↦
      i (-a s) x ▸ by simp [hB.thetaShift_thetaShift t, thetaShift_mem_of_dual, smul_smul, mul_comm,
      (by simpa using hB.thetaShift_add_mem (f := ·) · (a (e s)) (j s)), *]
  rcases finite_of_finrank_pos p, congr(($E g).1 w), congr(LinearMap.trace _ _ $E)
  simp_all [← r, -E, field]

