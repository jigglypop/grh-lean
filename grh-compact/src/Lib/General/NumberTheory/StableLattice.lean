import Lib.PadicHodge.PeriodRings.CpIntegers
import Lib.General.Algebra.FittingDuality

/-! General lemmas of algebraic number theory (textbook or folklore).

Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a lattice
(known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).

This file: Integer rings of finite Galois extensions of Q_ℓ: DVR, compact, directed; length versus
cardinality. Compact groups in GL_n of l-adic closure stabilise a lattice; integral characteristic
polynomials. -/

open IsLocalRing Module Nat Filter InfiniteGalois IntermediateField IsDiscreteValuationRing Matrix
  PadicInt Prod Set Subalgebra Units minpoly

attribute [instance 10] Subalgebra.instSMulSubtypeMem Subalgebra.instMulActionSubtypeMem moduleLeft
  Subalgebra.instDistribMulActionSubtypeMem Subalgebra.instSMulWithZeroSubtypeMem
  Subalgebra.instMulActionWithZeroSubtypeMem

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type}

/-- Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`. -/
abbrev CoeffRing : Type := range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.1, ((norm_algebraMap' ..).trans_le ·.2)⟩ ⊓
    K.toSubalgebra.restrictScalars ℤ_[ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} (x : ↑O)

instance : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ) := .trans _ ℚ_[ℓ] _

@[simp] lemma CoeffRing.norm_le_one : ‖x.1‖ ≤ 1 := by aesop

instance : Module.Finite ℤ_[ℓ] O := O.2.rec fun K e ↦ .of_fg (((IsIntegralClosure.finite _ ℚ_[ℓ] K
    _).1.map ((K.val.restrictScalars _).comp (integralClosure ..).val).toLinearMap).of_le
    (S := O.1.toSubmodule) (e ▸ fun x m ↦ have := monic (IsGalois.integral _ x); ⟨⟨⟨x, m.2⟩,
  coe_isIntegral_iff.1 ⟨_, Subtype.ext ‹_›, Polynomial.int_eval₂_eq (subring ℓ) _
  ((spectralValue_le_one_iff ‹_›).1 m.1) x ▸ aeval ..⟩⟩, ⟨⟩, rfl⟩))

lemma CoeffRing.dvd_iff_norm_le (y : ↑O) : x ∣ y ↔ ‖y.1‖ ≤ ‖x.1‖ := let ⟨_, K, rfl⟩ := O; ⟨fun ⟨c,
    h⟩ ↦ by simp [h, mul_le_of_le_one_right], fun _ ↦ ⟨⟨_, show ‖_‖ ≤ 1 by simp; bound, by
               aesop⟩, Subtype.ext (mul_div_cancel_of_imp' (by aesop)).symm⟩⟩

instance : DVR O := have := IsNoetherianRing.of_finite ℤ_[ℓ] O
  have : ValuationRing O := .iff_dvd_total.2 ⟨by simp [O.dvd_iff_norm_le, le_total]⟩
  {not_a_field' := Ideal.ne_bot_of_liesOver_of_ne_bot (not_a_field ℤ_[ℓ]) _}

instance : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ) := (subring ℓ).continuousSMul _

instance : CompactSpace O := Module.Finite.compactSpace ℤ_[ℓ] _

instance : IsDirectedOrder (CoeffRing ℓ) :=
    (monotone_const.inf (by tauto)).directed_le.directedOn_range.isDirectedOrder

variable {n : Type} [Fintype n] {G : Type} [Group G] {O : CoeffRing ℓ} (r :
  G →* GL n (PadicAlgCl ℓ))

/-- The O-valued u is an integral form of r: there is P in GL_n(ℚ̄_ℓ) with u(g) = P⁻¹r(g)P for
all g in G. -/
def IsLatticeIn (u : G →* Matrix n n O) := ∃ P, ∀ g, ↑(P⁻¹ * r g * P) = (u g).map O.1.val

