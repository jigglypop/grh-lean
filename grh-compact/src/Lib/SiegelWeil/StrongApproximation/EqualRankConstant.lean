import Lib.SiegelWeil.SingularForms.SingularForms

/-! Known result: Strong approximation for isotropic unitary groups. It is stated here for functions
on the full unitary group, where invariance under rational points, a split place, the compact group
and the torus of a hyperbolic plane forces constancy. The proof uses unipotent radicals and rational
quasi-reflections. Source: M. Kneser, Starke Approximation in algebraischen Gruppen I, J. reine
angew. Math. 218 (1965); G. Shimura, Arithmetic of unitary groups, Ann. of Math. 79 (1964); survey
A. Rapinchuk, MSRI Publ. 61 (2013).

This file: Automorphic function invariant at a split place, compact group and torus is constant. -/

open Matrix WeilData Space Splitting G Gf MulAction MatMul Set
attribute [local simp] smul_smul Prod.map
attribute [-simp] Algebra.smul_mul_assoc
