import Lib.General.NumberTheory.QuadFieldSplitting
import Gear.LaplaceMellin

/-! Known result: Landau's lemma on Dirichlet integrals of one sign. The form here allows real
simple poles of non-negative residue. It concludes that no pole lies right of the exponent of the
one-sided bound. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Lemma 15.1
(Widder, The Laplace Transform, 1941, II Thm 5b).

This file: Landau's lemma for one-sided bounds; Laplace transforms of
powers; logarithmic derivatives of
L-functions. -/

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric
  Nat Topology ComplexOrder AnalyticOnNhd Real Calc


variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-- For a Dirichlet character χ mod N, a prime d and every integer n, the character `quadTwist` χ d
mod Nd takes at n the value χ(n)·(n/d), where (n/d) is the Legendre symbol. -/
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n :=
  show _ = _ * (chiK d).ringHomComp (algebraMap ..) n by  grind [quadTwist, MulChar.mul_apply,
  changeLevel_eq_cast_of_dvd', apply_eq_zero_iff, IsCoprime.mul_right]

/-- For a Dirichlet character χ mod N and an odd prime d coprime to N, the twist of χ by the
Legendre symbol (·/d), a character mod Nd, is not principal. -/
lemma quadTwist_ne_one (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1 :=
  (quadraticChar_exists_neg_one (ZMod.ringChar_zmod_n d ▸ hd)).elim fun a _ e ↦ (chineseRemainder
  h 1 a.val).rec fun n _ ↦ by obtain := quadTwist_apply χ d n, (quadTwist χ d).mul_apply 1 n
                              simp_all [legendreSym, ← ZMod.natCast_eq_natCast_iff, neg_eq_self]

/-- E is measurable, O(e^v) on v ≥ 0; ∫₀^∞ E(v)e^{(1−s)v} dv continues from re s > 2 to a
meromorphic Φ with (s − 1)Φ(s) analytic on re s ≥ 1 and at most simple poles, of residue r(ρ), in re
ρ > 0. As (s − 1)Φ(s) takes the value 0 at s = 1, this allows no pole of Φ at 1. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) := Measurable E ∧ ∃ C Φ, Meromorphic Φ ∧ (∀ v ≥ 0, |E v| ≤ C *
  v.exp) ∧ (∀ s, 2 < re s → Φ s = ∫ v in Ioi 0, E v * ((1 - s) * v).exp) ∧ AnalyticOnNhd ℂ (fun s ↦
  (s - 1) * Φ s) {s | 1 ≤ s.re} ∧ ∀ ρ, 0 < ρ.re → (𝓝[≠] ρ).Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

lemma integrableOn_laplace_of_abs_le {C} (m : Measurable E) (h : ∀ v ≥ 0, |E v| ≤ C * v.exp) (hs :
  2 < s.re) : IntegrableOn (fun v ↦ E v * ((1 - s) * v).exp) (Ioi 0) :=
  Gear.LaplaceMellin.gearIntegrableOn_laplace_of_abs_le m h hs

/-- Laplace transform of a power: for complex s with re s > 0 and every natural number k, ∫₀^∞
t^k e^{−st} dt = k!/s^{k+1}. (Replaced via `Gear.LaplaceMellin.gearLaplace_pow_complex`.) -/
lemma laplace_pow (h : (-s).re < 0) k : ∫ t : ℝ in Ioi 0, t ^ k * exp (-s * t) = k ! / s ^ (k + 1)
  := Gear.LaplaceMellin.gearLaplace_pow_complex (by simpa using h) k

@[fun_prop] lemma analyticAt_entireL s : AnalyticAt ℂ (entireL χ) s := Differentiable.analyticAt (by
  grind [entireL, differentiable_LFunctionTrivChar₁, differentiable_LFunction]) s

lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]; grind [LFunction_ne_zero_of_one_le_re, LFunctionTrivChar₁_apply_one_ne_zero]

lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
  LSeriesHasSum (fun n ↦ χ n * Λ n) s (ite (χ = 1) 1 0 / (s - 1) - logDeriv (entireL χ) s) :=
  LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, by erw [entireL,
  logDeriv_apply, LSeries_twist_vonMangoldt_eq] <;> grind [LFunction_ne_zero_of_one_le_re, one_re,
  deriv_LFunctionTrivChar₁_apply_of_ne_one, LFunction_eq_LSeries, deriv_LFunction_eq_deriv_LSeries]⟩

lemma tendsto_sub_mul_logDeriv_entireL : (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
  Tendsto (fun z ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s) (𝓝 (analyticOrderNatAt (entireL χ)
  s + 0)) := have ⟨g, a, b, e⟩ := (analyticAt_entireL ..).analyticOrderAt_ne_top.1 (entireL_ne_zero
    χ le_rfl congr($((analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 ·) 1))
  ⟨by simp [e.eq_of_nhds, b], .congr' (mem_inf_principal.2 (by
    filter_upwards [e.deriv, e, a.continuousAt.eventually_ne b, a.eventually_analyticAt]
    cases analyticOrderNatAt (entireL χ) s <;> simp +contextual (disch := fun_prop) [logDeriv,
      field]
    grind)) (.const_add _ (.trans_eq (tendsto_inf_left (.mul (.sub_const le_rfl s)
  (a.deriv.div a b).continuousAt)) (by simp)))⟩

/-- Removable singularity: if s ↦ (s − a)Ψ(s), with value 0 at a, is analytic on the disc of
radius ε about z, a ≠ z, and a, σ lie in that disc, then the Taylor series of Ψ at z
converges at σ. (Replaced via `Gear.LaplaceMellin.gearSummable_taylor_of_removable`.) -/
lemma summable_taylor_of_removable {Ψ ε} {a z : ℂ} σ (D :
  AnalyticOnNhd ℂ (fun z ↦ (z - a) * Ψ z) (ball z ε)) (u : z ≠ a ∧ a ∈ ball z ε ∧ σ ∈ ball z ε) :
  Summable fun k ↦ (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z :=
  Gear.LaplaceMellin.gearSummable_taylor_of_removable σ D u.1 u.2.1 u.2.2

/-- Landau's lemma. Let E satisfy `IsPolar` with residues r, and let β > 0. If re r(x) ≥ 0 for
all real x > β and E(v) ≤ e^{(β−1)v} for large v, then r(ρ) = 0 whenever re ρ > β.

Known result: Landau's lemma on Dirichlet integrals of one sign.
(Replaced via `Gear.LaplaceMellin.gearLandau_residue_eq_zero`.) -/
lemma IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0 :=
  let ⟨m, _, _, M, hC, e, _, hres⟩ := h
  Gear.LaplaceMellin.gearLandau_residue_eq_zero m M hC e hres hβ hr hw hρ
