import Lib.Shimura.HeckeTower.WildType
import Lib.Shimura.Transfer.MarkedPairs

/-! Known result: the simple trace formula, with the Hecke trace on a definite group and the
vanishing of non-elliptic terms. Here the group is a definite unitary similitude group, the level is
neat, and finite sums over cosets replace Haar integrals. Non-elliptic terms cancel for a regular
test function with a cuspidal type at one split place (n odd), and such a function not killing a
given vector exists. Source: Dummigan, A simple trace formula for algebraic modular forms, Exp.
Math. 22 (2013); Arthur and Clozel, Simple algebras, base change and the advanced theory of the
trace formula (1989), ch. 1 §2, after Deligne and Kazhdan.

This file: Non-elliptic terms vanish for a cuspidal type, so marked and definite counts agree. -/

attribute [-instance] instCoeTCOfCoe
open Function NumberField Matrix Polynomial Set QuotientGroup MulAction Pointwise ConjAct Fintype
  IsCoprime IsIdempotentElem Multiplicative
attribute [local simp] mul_assoc mul_add add_mul sub_mul orbit mul_sub units_smul_def eq
  mul_self_mul SemiconjBy orbitRel_apply Quotient.eq aeval_self_charpoly

