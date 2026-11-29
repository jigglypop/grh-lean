import Lib.LocalGL.Green.LabelIdempotents

/-! Bad types have small share in the regular representation. For a product of groups GL_r(F_q),
types that are not good have share at most a multiple of 1/q per factor plus a term decaying
exponentially in the number of factors. This is a standard computation of Plancherel shares from
Green's degree formula and counts of squarefree and primitive polynomials over F_q, followed by a
union bound over the factors. Related work: Green, The characters of the finite general linear
groups, 1955; Dudko, Plancherel measures for GL(n,q), arXiv 0806.1345, 2008; Lidl–Niederreiter,
Finite Fields, ch. 3, 1983.

Good types and cubic twists of cuspidal characters. For r = 3, 9, 27, … and q ≡ 1 mod 9, a cuspidal
character of GL_r(F_q) from a faithful character of F_{q^r}^× has a cubic twist of the same kind
that avoids two given ones and agrees with it off irreducible characteristic polynomials. The twist
claim holds because cuspidal characters vanish off powers of irreducible polynomials by Green's
character table and the determinant is a cube for proper powers, and the rest is finite-field
counting. Related work: Green, The characters of the finite general linear groups, 1955;
Lidl–Niederreiter, Finite Fields, ch. 2–3, 1983.

This file: The bound `bad_share_le` for the share of bad types. Primitive labels: stable under
scaling of roots; norm of a generator generates. A
primitive cuspidal character has a cubic twist agreeing off irreducible characteristic
polynomials. -/

open Polynomial Finset Nat Fint Fintype Real minpoly ComplexOrder AlgebraicClosure
variable {k} [Field k] [Finite k] {c : k[X]} (a : kˣ) {r}

/-- c is a primitive label of degree r: an irreducible label of degree r (`IsLabel`) with a
root of multiplicative order q^r − 1 in the algebraic closure, q = |k|. -/
def IsPrimitiveLabel r (c : k[X]) := IsLabel r c ∧ Irreducible c ∧
  ∃ ξ : AlgebraicClosure k, c.aeval ξ = 0 ∧ IsPrimitiveRoot ξ (.card k ^ r - 1)

/-- The set of tuples (c_w) of polynomials over the finite fields k_w, each an allowed label of
degree r (no root x with x^M = 1), with at least one c_w irreducible with a primitive root. -/
noncomputable def goodTuples {ι} [Fintype ι] {k : ι → _} [∀ w, Field (k w)] [∀ w, Finite (k w)]
    M r := {c ∈ Fintype.piFinset fun w ↦ monicsOfDegree (k w) r |
  (∀ w, IsLabel r (c w) ∧ ∀ x, x ^ M = 1 → ¬(c w).IsRoot x) ∧ ∃ w, IsPrimitiveLabel r (c w)}

