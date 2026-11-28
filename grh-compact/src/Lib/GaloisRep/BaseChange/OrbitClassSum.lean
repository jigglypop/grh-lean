import Lib.Adelic.Hecke.ClassMean
import Lib.GaloisRep.Hilbert90.UnitaryHilbert90
import Lib.Adelic.Adeles.LocalComponents

/-! Auxiliary definitions and lemmas for base change (norm roots, matching pairs and cocycle
splitting for unitary matrices, a CM-field lemma), plus one general group-action lemma on class sums
of orbit counts.

Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local matching)
(known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Polynomial roots inverting the norm, matched pairs of test functions, splitting of
cocycles. Matching of unit functions at a principal tame level. Units with invertible skew part.
Class sum of orbit counts equals the mass of the stabiliser's classes. -/
seal Finset.univ Finset.sum Finset.prod

section

open Matrix U Function Polynomial Set
variable {R n A} [CommRing R] [Fintype n] (σ : R →+* R) [StarRing R] (h : ∀ _, σ _
  = _) (q) (u : R) (D : Subgroup Rˣ) (γ : U (1 : Matrix n n R)) (P z : Polynomial R) (j : A → _)

/-- The relation a·z(γ)* = z(γ) between a matrix a, a polynomial z and a unitary γ; when z(γ) is
invertible it says a = z(γ)/z(γ)*. -/
abbrev IsRootQuotient a := a * (z.aeval γ.1.1)ᴴ = z.aeval ↑γ

variable (n) in
/-- (1−u)z = 1−u and, for unitary γ of characteristic polynomial P: det z(A) ∈ D whenever P(A) =
0, and (uγ+1−u)·(Nz)(γ)* = (Nz)(γ), N the σ-norm. -/
def IsNormRoot := (1 - u) • z = (1 - u) • 1 ∧ ∀ γ : type_of% γ, γ.1.1.charpoly = P →
  (∀ m (A : Matrix (Fin m) (Fin m) R), P.aeval A = 0 → (z.aeval A).det ∈ D.1.map (Units.coeHom R)) ∧
  IsRootQuotient γ (twistedNorm (.map σ) q z) (1 + u • (γ - 1))

variable {σ} (K : Subgroup (type_of% γ))

/-- φ is twisted K-invariant and, over each σ-fixed characteristic polynomial, f and φ vanish or
a root z gives a = uz(γ)/uz(γ)* with φ(a) = f(g) if jg = γ = Nm a, and δ ∈ aK if Nm δ = γ,
φ(δ) ≠ 0. -/
def IsMatchingPair f (φ : _ → ℂ) := (∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * mapEnd h k) = φ δ) ∧
  ∀ P ∈ (·.1.1.charpoly) '' (j '' Function.support f ∪ twistedNorm (mapEnd h) q '' Function.support
  φ), P.map σ = P → ∃ z, IsNormRoot n σ q u D P z ∧ ∀ γ a, γ.1.1.charpoly = P →
  IsRootQuotient γ (u • z) a.1 → (∀ g, j g = γ → twistedNorm (mapEnd h) q a = γ → f g = φ a) ∧ ∀ δ,
  twistedNorm (mapEnd h) q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K

/-- Every s in K of twisted norm 1 admits t in K with (1−u)t = (1−u)·1 and u·t⁻¹sτ(t) = u·1. -/
def CocyclesSplit τ := ∀ s ∈ K, twistedNorm τ q s = 1 →
  ∃ t ∈ K, (1 - u) • t.1.1 = (1 - u) • 1 ∧ u • (t⁻¹ * s * τ t).1.1 = u • 1

attribute [-simp] IsUnit.dvd Polynomial.map_add _root_.map_eq_zero

attribute [local simp] Function.comp_def charpolyRev Matrix.map_add map_smul' reverse_charpoly
  aeval_comp map_comp indicator star cutAt cutGL mul_add mul_sub smul_smul sub_mul

variable {E} [Field E] [NumberField E]

lemma exists_isUnit_sub_star [h : NumberField.IsCMField E] : ∃ z : E, IsUnit (z - star z) := by
  simpa [DFunLike.ne_iff] using! h.complexConj_ne_one.symm

end

open MulAction DoubleCoset Function Finset HasFiniteType

/-- Let G act on X, ι embed H with image the stabiliser of e, and Δ, L be the preimages of Γ, K.
If f(g) counts the y in Γe with g⁻¹y in Ke, the class sum of f for (Γ, K) equals that of 1
for (Δ, L). -/
lemma classSum_card_orbit G H {X} [Group G] [Group H] [MulAction G X] [TopologicalSpace G]
    [TopologicalSpace H] {Γ K Δ L} [HasFiniteType Γ K]
    [HasFiniteType Δ L] e (ι : H →* G) {f} (S : G → Set X) (hι : Injective ι) (he : stabilizer G e =
  ι.range) (hΔ : Δ = Γ.comap ι) (hL : L = K.comap ι) (hf : ∀ g, ((S g).ncard : ℝ) = f g) (hS : ∀ g
  y, y ∈ S g ↔ y ∈ orbit Γ e ∧ g⁻¹ • y ∈ orbit K e) : classSum Γ K f = classSum Δ L 1 := by
  simp [SetLike.ext_iff] at *
  choose T _ _ using exists_transporter Γ (K := K)
  choose s _ _ using exists_transporter Δ (K := L)
  have {g} := (tsum_subtype (S g) 1).trans ((hasSum_sum (s := ⊤) fun (d : DoubleCosets Δ L) _ ↦
    hasSum_sum (s := T g (ι d.out)) fun γ _ ↦ hasSum_ite_eq (γ • e)
    (#(s d.out d.out) : ℝ)⁻¹).congr_fun fun _ ↦ ite_eq_iff'.2 ⟨by
    rw [hS]; rintro ⟨⟨⟨a⟩, ⟨⟩⟩, ⟨⟨k⟩⟩⟩
    cases' (he (a⁻¹ * g * k)).1 (by simp_all [mul_smul]) with h
    simp [*, sum_ite, out_eq', ↓card_classAut_out h, fun d ↦ (ext ((mul_left_surjective a).forall.2
      (by simp_all [smul_left_cancel_iff, mul_smul, mul_mem_cancel_left, mul_assoc]; grind)) :
      {γ ∈ T g (ι d) | a • e = γ • e} = (s h d).map ⟨_, (mul_right_injective a).comp hι⟩),
      -mem_classAut], by simp_all [orbit]; grind [mul_smul, sum_eq_zero]⟩).tsum_eq
  simp_all [classSum, out_eq', -mem_classAut, sum_comm, Rat.smul_def, mul_sum]
