import Lib.PadicHodge.Crystalline.HodgeTateFrame

/-! Known result: The Hodge-Tate cocharacter lies in the algebraic monodromy group. The result is
stated on coordinates in C_p, without algebraic groups or Tannakian categories. It says that a
polynomial that vanishes at the cyclotomically twisted Galois translates of a point, near the
identity, vanishes along the one-parameter torus. Source: Serre, Groupes algébriques associés aux
modules de Hodge-Tate, Astérisque 65 (1979), §1; Sen, Ann. of Math. 97 (1973).

This file: Hodge–Tate cocharacter lies in the Zariski closure of the image near the identity. -/

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T
open Finset Matrix LaurentPolynomial
