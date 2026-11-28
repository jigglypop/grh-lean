import Lib.Weil.Lift.Staircase

/-! Known result: A cusp form is large only away from the cusps (Siegel's argument). The statement
here is for unitary groups over a CM field, highest components of vector weights and forms of rapid
decay, with half the supremum in place of an attained maximum. The depth is the first minimum of the
lattice, and it is bounded below explicitly in weight and level. Source: C. Poor, D. Yuen, Linear
dependence among Siegel modular forms, Math. Ann. 318 (2000) 205-234, Thm 1.3; M. Eichler, Math.
Ann. 213 (1975) 281-291; for the factorisation, Gill, Golub, Murray, Saunders, Math. Comp. 28 (1974)
505-535.

This file: Rapidly decreasing holomorphic forms are large only away from cusps, explicit depth. -/

open NumberField Matrix Real Finset UpperHalfPlane Function Prod ComplexConjugate Space G
  Norms.L2Operator
attribute [local simp ←] dotProduct_mulVec stdForm_dotProduct_fst sqrt_inv Space.map_J exp_add
  exp_mul Real.exp_neg rpow_intCast sum_div exp_sub exp_sum mul_sum sum_mul coe_star_ringOfIntegers
  map_sum mat_snd mat_fst coe_algebraMap_Ô
attribute [local simp] vecMulVec_mul mul_vecMulVec vecMulVec_mulVec star_vecMul vecMul_diagonal
  vecMulVec_apply mul_sub sub_mul filter_or filter_eq' ne_of_gt exp_log mul_div div_mul_eq_mul_div
  sum_ite sub_mem ite_mem mul_assoc baseLattice star_mem_Ô sum_pos_iff_of_nonneg

/-- Let F ≠ 0 be rapidly decreasing, automorphic of level ς = −ς̄, Im Φ_wς ∈ (0,c], c ≥ 1,
holomorphic of weight in [−B,B], B ≥ 2, gap 1. Some z has F(z) ≠ 0, |F| ≤ 2|F(z)|, and
|F(g)| ≥ |F(z)| implies `Space.firstMinimum`(g) ≥ (Bc)^{−½}.

Known result: A cusp form is large only away from the cusps (Siegel's argument). -/
axiom exists_near_max {E n} [Field E] [CMType E] [Fintype n] {s : n → _} [Nonempty n] {V : Space E n
  s} {o u F} (B c) {ς : 𝓞 E} (ho : IsPosFirstOrder s o) (hu : ∀ w, HasHolGap s (u w) 1) (hu' :
  ∀ w i, |↑(u w i)| ≤ B) (h2 : 2 ≤ B) (c1 : 1 ≤ c) (hς : star ς = -ς) (hc : ∀ w, (Φ w ς.val).im ∈
  Set.Ioc 0 c) (hF : F ∈ rapidOfLevel V ς) (hH : IsAdelicHol o u F) (h0 : F ≠ 0) : ∃ z, F z ≠ 0 ∧
  (∀ x, ‖F x‖ ≤ 2 * ‖F z‖) ∧ ∀ g, ‖F z‖ ≤ ‖F g‖ → (√(B * c))⁻¹ ≤ (V.move g).firstMinimum
