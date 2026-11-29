import Lib.Adelic.Witt.SpaceOperations
import Lib.LocalGL.Green.LabelDegree

/-! Part of: Shintani descent for GL_n(F_q), with the lift named (known result; see
Lib.LocalGL.Shintani.ShintaniLifting).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Shintani norm via `IsRootChoice`: descent keeps inner products, commutes with induction;
extension. Frobenius reciprocity for parabolic induction from several diagonal blocks. Shintani
lifts for GL_n: definition, stability under parabolic induction and pointwise operations.
Torus-induced character lifts to the semidirect product; Brauer lift has a virtual lift. Green's
characters with squarefree labels are orthonormal irreducible characters of GL_r(F_q). -/

section

open Finset Function Subgroup ComplexConjugate Fint SemidirectProduct AddMonoidAlgebra ZMod
variable {E E' Γ G G'} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E] [Finite E']
  [Finite Γ] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

/-- For every s in E with π(s) = σ and every γ in G with s^{ord σ} = j(γ), h(s) = f(γ). -/
def DescendsOnCoset (j : G → E) (h : E → ℂ) (f : G → ℂ) := ∀ s γ, π s = σ → s ^ orderOf σ = j γ →
  h s = f γ

/-- j is injective and r(γ) is a conjugation-equivariant (ord σ)-th root of j(γ) over σ, such
that any x ∈ ker π conjugating one r(δ) to an r(γ) lies in j(G). -/
@[local grind] structure IsRootChoice (j : G →* E) (r : G → E) where
  injective : Injective j
  pow_eq γ : π (r γ) = σ ∧ r γ ^ orderOf σ = j γ
  map_conj v γ : r (v * γ * v⁻¹) = j v * r γ * (j v)⁻¹
  mem_range_of_conj x γ δ : π x = 1 → x * r δ * x⁻¹ = r γ → x ∈ j.range

variable {π σ} {j : G →* E} {r ρ h g α Y} (R : IsRootChoice π σ j r)

attribute [local simp] classInner mul_sum sum_mul Fintype.sum_prod_type Semiconj mem_centralizer_iff

attribute [-simp] mk_eq_inl_mul_inr

instance : Finite (G ⋊[α] Γ) := .of_equiv _ equivProd.symm

@[simp] lemma finMean_ite (u w : G ⋊[α] Γ → ℂ) : finMean (fun x ↦ ite (x.2 = 1) (u x) (w x)) =
  finMean w + (finMean (u <| inl ·) - finMean (w <| inl ·)) / Nat.card Γ := by simp [↓finMean_equiv
  equivProd.symm, finMean, ite_sub, ← sub_eq_iff_eq_add', ← sum_sub_distrib, field]; rfl

include R

omit R

open Matrix Hall GeneralLinearGroup Fintype Equiv Submodule
variable {k m n ι} [Field k] [Fintype m] [Fintype n] [LinearOrder ι] (b : n → ι)
  (F : ι → Hall k)

variable (k k' Z : Type*) {k₀} {R : _} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} (n : _) [Fintype n]

/-- The action of Gal(k'/k) on GL_n(k') by group automorphisms, applying the field automorphism
to each matrix entry. -/
noncomputable def galActionGL : Gal(k'/k) →* MulAut (GL n k') := .mk' (Units.mapEquiv
    ·.mapMatrix.toMulEquiv) (by tauto)

/-- The semidirect product GL_n(k') ⋊ Gal(k'/k), the Galois group acting on matrix entries. -/
abbrev GalSemidirect := _ ⋊[galActionGL k k' n] _

variable {k k' n} (Φ : GalSemidirect k k' n → ℂ) (X : Hall k₀)

variable (k₀) in
/-- The fixed field of σ ∈ Gal(k'/k) is k₀: the image of k₀ in k' is exactly the set of elements
fixed by σ. -/
abbrev HasFixedField (σ : Gal(k'/k)) := .range (algebraMap k₀ _) = fixedPoints σ

/-- For each σ ∈ Gal(k'/k) with fixed field k₀ and each s over σ in GL_n(k')⋊Gal(k'/k) whose
power s^{ord σ} is γ ∈ GL_n(k₀), Φ(s) = X(γ). -/
def DescendsTo := ∀ σ, HasFixedField k₀ σ →
  DescendsOnCoset rightHom σ (inl <| ·.map (algebraMap ..)) Φ X.evalGL

variable (F F' n)

/-- Some Z-combination Φ of characters of GL_n(k') ⋊ Gal(k'/k) descends, in the sense of
`DescendsTo`, both to F over k and to F' over k'. -/
def HasCommonLift := ∃ Φ ∈ virtualChars Z (GalSemidirect k k' n), DescendsTo Φ F ∧ DescendsTo Φ F'

/-- F lifts to F' over Z: for every m, one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k)
satisfies `DescendsTo` for both F (over k) and F' (over k'). -/
def Lift := ∀ m, HasCommonLift Z F F' (Fin m)

variable {Φ Z F F' n}

attribute [local simp] DescendsTo DescendsOnCoset Hall.evalGL HasCommonLift

@[simp] lemma DescendsTo.iff_comp_inl_eq_evalGL : DescendsTo Φ F' ↔ (Φ <| inl ·) = F'.evalGL :=
  ⟨by bound, fun h σ s ↦ by simp_all [funext_iff, σ.ext (g := 1) (s.le ⟨·, rfl⟩)]⟩

/-- If one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k) descends (`DescendsTo`) to F over k
and to F' over k', then the dimension m parts of F and F' form a lift over Z in all ranks. -/
lemma Lift.rankPart_of_descendsTo {m} (l : HasCommonLift Z F F' (Fin m)) : Lift Z (rankPart m F)
  (rankPart m F') := (eq_or_ne · m |>.rec (·.symm ▸ by simpa) (⟨0, by simp [·]⟩))

lemma Lift.lift_constOne : Lift Z (@constOne k _) (@constOne k' _) := fun _ ↦ by aesop

@[simp] lemma Lift.one : Lift (k := k) (k' := k') Z 1 1 := rankPart_of_descendsTo (lift_constOne 0)

variable [Finite k']

open Module Algebra TensorProduct LinearMap FiniteField
variable (k k' : Type*) {K L} {m : _} [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k']
  [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] (θ : MulChar K ℂ)
  [Field L] [Finite L] [Algebra k L]

attribute [local simp] classInner Hall.evalGL leftMulMatrix_eq_repr_mul
  DescendsOnCoset add_eq_zero_iff_neg_eq DescendsTo

end

open Polynomial Hall Classical
variable {k K n r} [Field k] [Finite k] [Field K] [Algebra k K] (T) [IsFaithfulMulChar K T]
  [Fintype n] {c P : k[X]} (hc : IsLabel r c)

attribute [local simp] skew_mul skew_of_isCuspidal isCuspidal_greenTau rankInner_greenTau IsLabel
  Irreducible.ne_one Monic.def irreducible_X_sub_C

/-- For T injective and χ a multiplicative character of k, the class function attached to the
label X − x_χ equals χ∘det in dimension 1 and zero in other dimensions. -/
lemma labelChar_X_sub_C χ : labelChar T (Polynomial.X - C (charName T χ).1 : k[X]) =
  (detChar χ).rankPart 1 := by
  ext _ g
  have (η : K → ℂ) := mul_apply_eq_zero_of_dim_lt (greenCuspidal_eq_zero_of_dim_lt_one η)
    (one_sub_constOne_pow_eq_zero 1) (simClassOf g)
  simp_all [greenTau, epsilon_singleton, detChar, -map_mul, mul_sub, add_eq_zero_iff_eq_neg,
    ← map_neg, aroots, thetaChar_charName,
    g.charpoly_natDegree, congr(aroots $(g.charpoly_monic.eq_X_add_C _) K)]

include hc

lemma skew_greenTau_labelChar_eq_zero {d e} (i : Irreducible P) : IsLabel e P → e = d → ¬P ∣ c →
    skew d (greenTau T P) (labelChar T c) = 0 := hc.induction_irreducible_mul K (by grind [skew_mul
  (F := 1), isCuspidal_greenTau, i.natDegree_pos, IsLabel]) (by aesop (add simp i.prime.dvd_mul))

lemma skew_detChar_labelChar_eq_zero {χ} : c.eval (charName T χ).1 ≠ 0 →
  skew 1 ((detChar χ).rankPart 1) (labelChar T c) = 0 :=
  by simp_all [← labelChar_X_sub_C T, dvd_iff_isRoot, skew_greenTau_labelChar_eq_zero]
