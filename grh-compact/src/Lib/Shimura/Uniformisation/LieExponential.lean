import Lib.General.Analysis.HolomorphicIntegral

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Theta functions on complex tori, Riemann form, semicharacters, Heisenberg translations,
basic API. Exponential map of a compact commutative complex Lie group has lattice kernel. -/

noncomputable section

section


open Complex LinearMap Submodule FourierTransform

open scoped Real

instance : SMulCommClass ℂ ℝ ℂ := inferInstance

instance : ContinuousAdd ℂ := inferInstance

/-- The standard additive character of the reals, as a complex exponential. -/
@[simp] lemma coe_fourierChar_eq_exp t : 𝐞 t = exp (2 * π * I * t) := by
  simp [Real.fourierChar_apply, mul_right_comm]

/-- A finite-dimensional complex normed space. -/
class FinComplexSpace V extends NormedAddCommGroup V, NormedSpace ℂ V, Module.Finite ℂ V

attribute [instance 100] FinComplexSpace.toNormedAddCommGroup FinComplexSpace.toNormedSpace

instance : FinComplexSpace ℂ where

instance {ι V} [Fintype ι] [FinComplexSpace V] : FinComplexSpace (ι → V) where

/-- The continuous complex-valued forms B(u, v) on V that are real-linear in u and
complex-linear in v. -/
abbrev RealComplexForm V [FinComplexSpace V] := V →L[ℝ] V →L[ℂ] ℂ

variable {V V'} [FinComplexSpace V] [FinComplexSpace V'] (L : Submodule ℤ V)

instance : FinComplexSpace (V × V') where

/-- A lattice of full rank. -/
class abbrev IsFullRankLattice := DiscreteTopology L, IsZLattice ℝ L

variable {L} (φ : V' →L[ℂ] V) (B : RealComplexForm V) (χ : V → ℂ) (u v : V)

/-- The type `RealComplexForm` V of forms on V, tagged with a subgroup L of V (the lattice) that
`RealComplexForm.thetaSpace` and `RealComplexForm.dualLattice` read from the type; no condition is
imposed. -/
abbrev LatticeForm (_ : Submodule ℤ V) := RealComplexForm V

/-- The pull-back (u, v) ↦ B(φu, φv) of B along a continuous complex-linear map φ from V' to V. -/
@[simps! apply_apply] def RealComplexForm.pullForm :=
  (φ.precomp ℂ).restrictScalars ℝ ∘L B ∘L φ.restrictScalars ℝ

/-- The complex vector space of entire functions f on V with f(z + l) = χ(l)·exp(B(l, z) + B(l,
l)/2)·f(z) for all l in L and all z. -/
def RealComplexForm.thetaSpace (B : LatticeForm L) :=
  ofLinearComb (R := ℂ) {f | Differentiable ℂ f ∧ ∀ l ∈ L, ∀ z, f (z +
  l) = χ l * (B l z + B l l / 2).exp * f z} ⟨0, by simp⟩ (by simp +contextual [field]; fun_prop)

/-- The Riemann form of B: the real bilinear form (u, v) ↦ Im(B(u, v) − B(v, u))/(2π) on V, as
an additive map in B. -/
def RealComplexForm.riemannForm : RealComplexForm V →+ LinearMap.BilinForm ℝ V := .mk' (fun B ↦ by
  apply mk₂ ℝ fun u v ↦ (B u v - B v u).im / (2 * π) <;> simp <;> grind) (by simp [ext_iff₂]; grind)

/-- The complex number exp(2πi E(u, v)) of modulus one, where E is the Riemann form
`RealComplexForm.riemannForm` of B. -/
abbrev RealComplexForm.riemannPhase : ℂ := 𝐞 (B.riemannForm u v)

lemma riemannForm_def : B.riemannForm u v = (B u v - B v u).im / (2 * π) := rfl

/-- Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and χ(l + m) =
χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B. -/
@[mk_iff] class IsAppellHumbert (B : LatticeForm L) (χ : V → ℂ) where
  re_symm u v : (B u v).re = (B v u).re
  norm_eq_one : ∀ l ∈ L, ‖χ l‖ = 1
  semicharacter : ∀ᵉ (l ∈ L) (m ∈ L), χ (l + m) = χ l * χ m * exp (π * I * B.riemannForm m l)

/-- The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0. -/
@[mk_iff pr_iff] class IsPosRiemann where riemannForm_pos : ∀ u ≠ 0, 0 < B.riemannForm u (I • u)

/-- Twisted translation by a: the complex-linear map sending a function f on V to z ↦ exp(−B(a,
z) − B(a, a)/2)·f(z + a). -/
@[simps! -isSimp apply] def RealComplexForm.thetaShift a := (fun z ↦
  (-(B a z + B a a / 2)).exp) • funLeft ℂ ℂ (· + a)

/-- The dual of L for the Riemann form E of B: the subgroup of all v in V with E(v, l) an
integer for every l in L. -/
def RealComplexForm.dualLattice (B : LatticeForm L) := (B.riemannForm.dualSubmodule L).copy
  {v | ∀ l ∈ L, ∃ n : ℤ, B.riemannForm v l = n} (by simp [BilinForm.dualSubmodule, eq_comm])

export RealComplexForm
  (pullForm pullForm_apply_apply riemannForm thetaShift thetaShift_apply thetaSpace)

attribute [local simp] isAppellHumbert_iff exp_add exp_neg mul_add mul_pow ofLinearComb
  exp_eq_one_iff thetaSpace mul_div Real.pi_pos add_div pr_iff exp_sub funext_iff fieldEq
  riemannForm add_right_comm thetaShift_apply

attribute [local simp ←] exp_nsmul zsmul_eq_mul'

@[fun_prop] lemma differentiable_of_symm (s : ∀ u v, B u v = B v u) : Differentiable ℂ B :=
  { B with map_smul' := by aesop }.differentiable

@[fun_prop, local simp] lemma differentiable_thetaShift {f} : Differentiable ℂ f →
    Differentiable ℂ (B.thetaShift u f) := (.mul (by fun_prop) <| ·.comp (by simp))

lemma riemannForm_pullForm u v : riemannForm (B.pullForm φ) u v = B.riemannForm (φ u) (φ v) := rfl

variable {B B' f g} (n : ℕ)

lemma riemannForm_swap : B.riemannForm v u = -B.riemannForm u v := by simp

@[simp] lemma riemannForm_self : B.riemannForm u u = 0 := by simp

lemma eq_zero_of_exp_eq_one {W} [AddCommGroup W] [Module ℝ W] (φ : W →ₗ[ℝ] ℝ) : (∀ x,
  (𝐞 (φ x)).1 = 1) → φ = 0 := by grind [(φ.surjective · 2⁻¹).mt, coe_fourierChar_eq_exp,
  exp_pi_mul_I, ofReal_inv, ofReal_ofNat 2]

@[simp] lemma thetaShift_zero : B.thetaShift 0 f = f := by simp

@[simp] lemma thetaShift_mul : (B + B').thetaShift u (f * g) =
  B.thetaShift u f * B'.thetaShift u g := by simp

@[simp] lemma thetaShift_pow : (n • B).thetaShift u (f ^ n) = B.thetaShift u f ^ n := by simp

lemma isPosRiemann_of_re_pos (h : ∀ u ≠ 0, 0 < (B u u).re) : IsPosRiemann B := by
  have := (h <| I • ·); simp_all; grind

lemma IsPosRiemann.nsmul (h : IsPosRiemann B) {n} : n ≠ 0 →
  IsPosRiemann (n • B) := by simp_all [zero_lt_iff]

instance [h : IsPosRiemann B] [NeZero n] : IsPosRiemann (n • B) := h.nsmul NeZero.out

variable {B B' : LatticeForm L} {χ χ' l m a} [hB : IsAppellHumbert B χ] (ha :
  a ∈ B.dualLattice) (hf : f ∈ B.thetaSpace χ)

/-- The term exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of the Poincaré series at (x, y), for
l in L. -/
def IsAppellHumbert.poincareTerm (_ : IsAppellHumbert B χ) x y (l : L) :=
  (B x (y - x + l) - B l y - B l l / 2).exp / χ l

/-- The Poincaré series K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of
Appell–Humbert data (B, χ). -/
def IsAppellHumbert.poincareSeries x y := tsum (hB.poincareTerm x y)

lemma mem_dualLattice_nsmul : a ∈ ((m : ℕ) • B).dualLattice ↔ m • a ∈ B.dualLattice :=
  forall_congr' (by simp)

include hB

attribute [-simp] riemannForm ofReal_div

lemma IsAppellHumbert.sub_eq_riemannForm :
  B u v - B v u = 2 * π * I * B.riemannForm u v := by simp_all [Complex.ext_iff, riemannForm]

lemma IsAppellHumbert.thetaShift_thetaShift u v : B.thetaShift u (B.thetaShift v f) = exp (π * I *
  B.riemannForm u v) • B.thetaShift (u + v) f := by simp [← exp_add]; grind [sub_eq_riemannForm]

lemma IsAppellHumbert.add : IsAppellHumbert B' χ' → IsAppellHumbert (B + B') (χ * χ') := by aesop

lemma IsAppellHumbert.neg : IsAppellHumbert (-B) χ⁻¹ := by aesop

instance IsAppellHumbert.nsmul : IsAppellHumbert (n • B) (χ ^ n) := by simp_all [mul_left_comm]

instance IsAppellHumbert.shift a (C : RealComplexForm V := B) : IsAppellHumbert B fun l ↦
  χ l * C.riemannPhase l a := by simp_all

lemma IsAppellHumbert.thetaShift_comm u v : B.thetaShift u (B.thetaShift v f) =
    B.riemannPhase u v • B.thetaShift v (B.thetaShift u f) := by simp [← hB.sub_eq_riemannForm]

lemma IsAppellHumbert.ne_zero : l ∈ L → χ l ≠ 0 := by grind [IsAppellHumbert, norm_zero]

lemma IsAppellHumbert.le_dualLattice : L ≤ B.dualLattice := fun l _ _
  _ ↦ by
  have := hB.3 l; have := @hB.ne_zero; simp_all [riemannForm_swap l, add_comm l, ← ofReal_intCast]

lemma IsAppellHumbert.exp_riemannForm_pow_eq_one {n m b} : n • a ∈ L → m • b ∈ L →
  exp (π * I * B.riemannForm a b) ^ (2 * n * m) = 1 :=
  (by simpa [← @ofReal_inj (_ * _)] using hB.le_dualLattice · _ ·)

lemma IsAppellHumbert.of_riemannForm_eq (h : IsAppellHumbert B' χ') (e : B.riemannForm =
  B'.riemannForm) (k : ∀ l ∈ L, χ l = χ' l) : f ∈
  B.thetaSpace χ → (fun z ↦ ((B' z z - B z z) / 2).exp * f z) ∈ B'.thetaSpace χ' := by
  apply And.imp (((differentiable_of_symm (B' - B) _).clm_apply _).mul_const _).cexp.mul <;> intros
    <;> simp [← exp_add, ← mul_rotate (exp _), *] <;> grind [sub_eq_riemannForm]

include hf

omit hB in lemma thetaShift_of_mem : l ∈ L → B.thetaShift l f = χ l • f := by aesop

lemma IsAppellHumbert.thetaShift_add_mem u : l ∈ L → B.thetaShift (u + l) f =
  (exp (-(π * I * B.riemannForm u l)) * χ l) • B.thetaShift u f := by simp_all [mul_smul,
  ← map_smul (B.thetaShift u), ← thetaShift_of_mem hf, hB.thetaShift_thetaShift]

lemma IsAppellHumbert.thetaShift_mem a : B.thetaShift a f ∈ B.thetaSpace fun l ↦
  χ l * B.riemannPhase l a := by simp_all [← hB.sub_eq_riemannForm]

include ha in lemma IsAppellHumbert.thetaShift_mem_of_dual : B.thetaShift a f ∈ B.thetaSpace χ :=
  (thetaShift_mem hf a).imp_right (forall₂_imp (ha · · |>.rec (by simp_all [riemannForm_swap a])))

/-- For Appell–Humbert data and a in the dual lattice of L, the twisted translation `thetaShift` by
a, as an endomorphism of the theta functions of type (B, χ). -/
abbrev IsAppellHumbert.thetaShiftEnd (a : B.dualLattice) := (B.thetaShift a).restrict fun _ ↦
  hB.thetaShift_mem_of_dual a.2

omit hB

lemma thetaSpace.mul : g ∈ B'.thetaSpace χ' → f * g ∈ (B + B').thetaSpace (χ * χ') := by aesop

lemma thetaSpace.pow n : f ^ n ∈ (n • B).thetaSpace (χ ^ n) := by aesop

end

open Filter Topology Submodule AddSubgroup tangentConeAt Ultrafilter

