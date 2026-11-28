import Lib.DiscreteSeries.Rigidity.HighestVectors

/-! Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors. The statement here is for U(p,q) and parameters with large gaps, assumes no irreducibility,
and concludes with the matrix coefficient of the highest vector. The proof is a growth estimate for
the compact Casimir operator along the filtration, with explicit norm bounds. Source: R.
Parthasarathy, Classification of discrete series by minimal K-type, Represent. Theory 19 (2015)
167-185, Thm 1.1; earlier Hotta-Parthasarathy, Invent. Math. 26 (1974) 133-178; Schmid, Ann. of
Math. 102 (1975) 535-564; Vogan-Zuckerman, Compositio 53 (1984) Prop 6.1; Nelson, Analytic vectors,
Ann. of Math. 70 (1959) 572-615.

This file: Casimir bounds and linear growth of the Lie algebra action along the filtration. Compact
Casimir grows along the filtration, so the lowest K-type occurs once. -/

open Int Calc Complex ComplexOrder Finset Fintype GlModule InnerProductSpace Module Sgn Submodule

variable {n} [Fintype n] {H I} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] (ε : n →
  ℤˣ) (ρ : GlModule n H) (J : I → End ℂ H) {ν : n → ℤ} {l : HCParam ε} {x : H} {y s A} [hg :
  l.HasGap A]

variable {ε} {ρ : GlModule n H} {J : I → End ℂ H} {x : H} {y : _} {s : ℕ} {A : ℝ}

attribute [-simp] Module.End.ofNat_apply

attribute [local simp ←] ofReal_pow mul_sum

attribute [local simp] sum_prod_type E_mem_filtration Ring.lie_def add_mul mul_add mul_sub
