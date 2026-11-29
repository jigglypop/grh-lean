import New.Exchange.AlgebraicPartDefs

/-! Part of: Non-lifts sharing one Hecke root have zero theta periods (see
New.Rows.MemberOrthogonality).

This file: Vanishing descent for one level datum passes to all data, via reflection sums. -/

open Classical Finset Fint Gf IsLocalRing Kf MatMul Matrix Space Valued

variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n}


attribute [-simp] Sum.elim_inl Sum.elim_inr map_sub submatrix_id_mul

