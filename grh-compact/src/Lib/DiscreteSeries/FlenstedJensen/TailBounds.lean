import Lib.DiscreteSeries.CuspKernel.SchurOrthogonality

/-! Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
(known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).

This file: Explicit Lipschitz bound for the coefficient; crude bound for degree times tail
integrals. -/

open Fintype GlModule MatMul MeasureTheory Ring U Matrix.Norms.L2Operator

variable {n} [Fintype n] {ε l} [Nonempty n] {B} [hg : @HCParam.HasLargeGap n _ ε l B] {L : ℕ}
  (hL : ∀ a, |l a| ≤ L) (x g : USign ε)

include B hL

/-- For l=2λ of gap 500n³+B with all |l_a| ≤ L and a natural number c > 8n², the function
deg_λ·(2/‖g‖)^c is integrable on U(diag ε), with integral at most 8(2000(n+L+1)⁶)^{2n²}·2^c. -/
axiom integral_tail_le :
    ∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : HCParam ε} [Nonempty n] {B : ℕ} [hg : HCParam.HasLargeGap l B] {L : ℕ},   (∀ (a : n), |l a| ≤ (↑L : ℤ)) →     ∀ (c : ℕ),       8 * Fintype.card n ^ 2 < c →         have f : ↥(USign ε) → ℝ := fun (g : ↥(USign ε)) ↦ HCParam.formalDegree l * (2 / ‖(↑(↑g : GL n ℂ) : Matrix n n ℂ)‖) ^ c;         @MeasureTheory.Integrable _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace f MeasureTheory.MeasureSpace.volume ∧ (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace MeasureTheory.MeasureSpace.volume fun (g : ↥(USign ε)) ↦ f g) ≤ 8 * (2000 * (HAdd.hAdd (α := ℝ) (↑(Fintype.card n) : ℝ) (↑L : ℝ) + 1) ^ 6) ^ (2 * Fintype.card n ^ 2) * 2 ^ c
