import Lib.Weil.Fock.OscillatorPair
import Gear.ThetaCalculus

/-! Part of: Products of theta forms detect all good forms (see New.Rows.Separation).

This file: Explicit degree-uniform decay of Heisenberg matrix coefficients of homogeneous Fock
vectors. -/

open scoped Matrix
open MeasureTheory Real Fintype MvPolynomial Matrix.Norms.L2Operator Heisenberg IsVacuum Rep WithLp

/-- Let P be homogeneous of degree d in |ι| > 0 variables, v = v_P, σ in U(ε), A ≥ d + |ι| and n
natural numbers, y ≠ 0. Then |⟨v, ϱ(y)ω(σ)v⟩| ≤ (4(A+n))^n |y|^{−2n} ‖σ‖^{|ι|+2n} ⟨v,v⟩,
with Euclidean and ℓ² operator norms. -/
lemma norm_realInner_realHeisOp_le {ι : Type} [Fintype ι] [Nonempty ι] {ε P v y} (σ : USign (n := ι)
  ε) (hv : v = polyVector ε P) {d A n} (hP : ∀ (c : ℝ) x, eval (c • x) P = c ^ d * eval x P) (hA :
  d + card ι ≤ A) (h0 : A ≠ 0) (hy : 0 < ‖toLp 2 y‖) : ‖realInner v (realHeisOp y (realWeil σ v))‖ ≤
  ‖σ.1.1‖ ^ (card ι + 2 * n) * (realInner v v).re * (4 * (A + n)) ^ n * ‖toLp 2 y‖⁻¹ ^ (2 * n) := by
  rw [← (realInner v).comp_apply]
  simp [↓map_integrated_eq_integral, weilRep, realAction, modelInner_self]
  have hdec := Gear.ThetaCalculus.gear_gaussian_rescaled_decay_integral
    (μ := realMeasure ι)
    (F := fun x => v x * ((realHeis ε).β y (σ.1.1 *ᵥ x) *
      realInner v (heisRep.ρ (y + σ.1.1 *ᵥ x) vacElem)))
    (v := fun x => v x) (σ := σ.1.1) (y := y) (S := ‖σ.1.1‖) (d := d) (A := A) (n := n)
    hA h0 hy (U.one_le_norm σ) (fun x => σ.1.1.l2_opNorm_mulVec (toLp 2 x))
    (fun x => by
      simp [← conj_modelInner, ↓modelInner_heisOp_vacElem, mul_comm, add_comm])
    (((realAction ε).2 σ).add_right _ y)
    (fun c hc => ⟨(integrable_norm_sq v).comp_smul (R := c⁻¹) (by positivity), by
      rw [Measure.integral_comp_inv_smul (realMeasure ι) (fun x => ‖v x‖ ^ 2) c]
      simp [abs_of_pos hc, ← pow_mul, mul_comm]⟩)
    (fun x => by
      have hc : (0 : ℝ) < Real.sqrt ((n : ℝ) / A + 1) := Real.sqrt_pos.2 (by positivity)
      simp (disch := positivity) [hv, realVac, star_dot_self_eq_norm_sq, sq, ← exp_nat_mul,
        mul_assoc, ← exp_add, field, star_trivial, hP, abs_of_pos hc])
  calc
    ‖realMultiplier σ‖ *
        ‖∫ x, v x * ((realHeis ε).β y (σ.1.1 *ᵥ x) *
          realInner v (heisRep.ρ (y + σ.1.1 *ᵥ x) vacElem)) ∂realMeasure ι‖
        ≤ ‖σ.1.1‖ ^ card ι *
            (‖σ.1.1‖ ^ (2 * n) * (∫ x, ‖v x‖ ^ 2 ∂realMeasure ι) * (4 * ((A : ℝ) + n)) ^ n *
              ‖toLp 2 y‖⁻¹ ^ (2 * n)) :=
      mul_le_mul (norm_realMultiplier_le σ) hdec (norm_nonneg _) (by positivity)
    _ = ‖σ.1.1‖ ^ (card ι + 2 * n) * (∫ x, ‖v x‖ ^ 2 ∂realMeasure ι) * (4 * ((A : ℝ) + n)) ^ n *
          (‖toLp 2 y‖ ^ (2 * n))⁻¹ := by
      rw [pow_add, inv_pow]; ring
