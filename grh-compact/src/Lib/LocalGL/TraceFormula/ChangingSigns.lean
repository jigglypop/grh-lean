import Lib.GaloisRep.BaseChange.BaseChangePlaces
import Lib.ClassField.Global.CMNorms
import Lib.Shimura.IntegralModel.NeatLevel

/-! Part of: Comparison of simple trace formulas for unitary groups that differ only at real places
(known result; see Lib.LocalGL.TraceFormula.TraceComparison).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Finitely many double cosets of frames of given signature (finite class number). Changing
real signs of elliptic classes by a global element locally a norm. -/

open Finset Polynomial RingHom AdjoinRoot Algebra ComplexOrder Equiv IsAlgClosed Lagrange Matrix
  MulAction NumberField

/-- Let V be an open subgroup of GL_n of the finite adeles of E, and K = `GU` ∩ V.
Only finitely many double cosets GL_n(E) x K contain an x with `IsSignedFrame` x ℓ for some
complex matrix ℓ. -/
lemma finite_isSignedFrame_classes {E n} [Field E] [CMBase E] [Fintype n] {V} (hV : V.IsOpen) :
    (DoubleCoset.mk toFinGL.range (GU E n ⊓ V) '' {x | ∃ ℓ, IsSignedFrame x ℓ}).Finite := by
  have U B h : ∃ a : GL n ℂ, (star a * B * a).1 ∈ unitary _ :=
    ⟨cfcUnits (√|·⁻¹|) B (by grind [Units.zero_notMem_spectrum]), by simpa [star_trivial, cfc_mul,
      cfc_id', ← cfc_star, finite_real_spectrum.continuousOn, h] using ((cfc_unitary_iff
      (fun x ↦ √|x⁻¹| * x * √|x⁻¹|) B.1).2 (by grind [star_trivial, Units.zero_notMem_spectrum]))⟩
  choose! g G using (@_root_.id <| ∃ x, IsFrameFor · x ∧ @QuotientGroup.mk _ _ V x = ·)
  refine (exists_finite_gram (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (isCompact_closedBall_prod_integral.matrix.prod
    (isCompact_closedBall_prod_integral.matrix.image_auto .op)))).elim fun _ ⟨_, hF, hC, H⟩ ↦
    (hF.image2 (⟦g ·.2 ·⟧) (finite_quotient_image_of_isCompact hV (hC.image_auto (·.1)))).subset
    fun _ ⟨x, ⟨_, J, h@⟨ν, _⟩, p⟩,
    e⟩ ↦ e ▸ (((exists_ne v₀).imp fun v ↦ (by simpa [·] using p v)).elim fun v p ↦ ?_)
  obtain ⟨J, rfl⟩ := isUnit_of_mapMatrix _ p.isUnit
  choose a u using by simpa using fun w ↦ U (.map (Φ w) J) h.isHermitian_map
  choose Z d o hy hY using H J (mkAdelicGL (a, x)) (Set.mem_of_eq_of_mem (Units.ext (by
    apply matrix_ext_𝔸 <;> push_cast [Matrix.map_mul] <;> tauto)) (y := mkAdelicGL ((Unitary.toUnits
    ⟨_, u ·⟩), ν.map ((finAdeleIncl ℚ E).domRestrict _).1 • 1)) (by simp [Set.matrix, ← map_inv,
             entry_norm_bound_of_unitary, u, ite_mem, pi_norm_le_iff_of_nonneg, Units.smul_def]))
  obtain rfl := _root_.funext fun i ↦ by_contra (((Z.map _).isUnit.posDef_star_left_conjugate_iff.2
    p).diag_pos.ne' <| by simpa [mul_apply] using congr(Φ v $(o ⟨i, ·⟩ ⟨i, ‹_›⟩)))
  set Y := (star Z * J)⁻¹
  exact (G _ _ ⟨_, (IsFrameFor.conj_iff (toFinGL Y⁻¹ * _) Y).2 (by simpa), rfl⟩).elim fun b e ↦ ⟨_,
    hY, _, ⟨_, ⟨_, hy, rfl⟩, .trans (by simp; tauto) e⟩, (DoubleCoset.eq ..).2 ⟨_, ⟨Y, rfl⟩, _,
    ⟨⟨1, rfl, b.mul_iff.1 (by simpa [IsFrameFor.conj_iff])⟩, QuotientGroup.eq.1 e⟩, by simp⟩⟩

variable {E n Z : Type} [Field E] [Fintype n] {y : GL n E}

/-- For y in GL_n(E) with separable characteristic polynomial P and an embedding t of E into ℂ,
the numbering `numberedRoots` lists the complex roots of t(P), each once. -/
lemma roots_eq_map_numberedRoots (h : y.1.charpoly.Separable) t : (y.1.charpoly.map t).roots =
  (@univ n).1.map (numberedRoots
  t y.1.charpoly) := Classical.epsilon_spec ((Function.Embedding.exists_of_card_eq_finset (s :=
  ⟨_, nodup_roots h.map⟩) (by simp [card_roots_eq_natDegree])).imp fun _ ↦ val_inj.2 ∘ .symm)

attribute [local simp] charpoly_map map_smul' eval_map map_aeval_matrix mul_assoc

lemma isRoot_numberedRoots (h : y.1.charpoly.Separable) t (i : n) : (y.map t).1.charpoly.IsRoot
  (numberedRoots t y.1.charpoly i) := isRoot_of_mem_roots (by simp [roots_eq_map_numberedRoots h])

variable [CMType E]

lemma eval_interpolate_univ_node (r : n ↪ ℂ) f i :
    (interpolate univ r f).eval (r i) = f i := eval_interpolate_at_node _ r.2.injOn (by simp)

/-- y has irreducible characteristic polynomial, ν ≠ 0, yᴴβy = νβ, and under each embedding of
the CM type all complex roots r of that polynomial satisfy r r̄ = ν. -/
def IsEllipticSimilitude (ν : ℚ) (y : GL n E) β := Irreducible y.1.charpoly ∧ ν ≠ 0 ∧ y.1ᴴ * β * y =
  (ν : E) • β ∧ ∀ᵉ (w) (r ∈ (y.1.charpoly.map (Φ w)).roots), r * star r = ν

/-- (x, y) has type ε: y has irreducible characteristic polynomial with complex roots satisfying
r r̄ = ν, and some β over E has yᴴβy = νβ, xᴴβx ∈ F and βp_w(y) positive definite at each
infinite w, p_w interpolating the signs ε_w at the numbered roots. -/
def HasSignType (ε : _ → n → ℤˣ) ν (y : GL n E) (F : Set _) (x : GL n (𝔸f E)) := ∃ β,
  IsEllipticSimilitude ν y β ∧ xᴴ * β.map (↑) * x.1 ∈ F ∧ ∀ w, (β.map (Φ w) *
  (interpolate univ (numberedRoots (Φ w) y.1.charpoly) (ε w ·)).aeval (y.1.map (Φ w))).PosDef


