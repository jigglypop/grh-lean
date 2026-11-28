import Lib.CM.LocalHeight.EulerAdditionFormula
import New.Columns.SizeEstimates
import New.Rows.MemberKernels

/-! Some jet is no more divisible than predicted. For orders near the weights w, every prime p and
every p-adic embedding, some jet on a fixed number of copies, divided by one non-zero number with
small conjugates that serves all p, is no more divisible by p than the prime weight predicts, and
this upper bound on valuations is needed to divide out the Hecke values. Sharpness for one curve
(slope p/(p^2-1), attained in infinitely many degrees) is known. Related work: Bannai–Kobayashi,
Algebraic theta functions and Eisenstein–Kronecker numbers (arXiv v1, Thm 4.1), 2006;
Bannai–Kobayashi–Yasuda, Radius of convergence of the p-adic sigma function, 2017;
Schneider–Teitelbaum, p-adic Fourier theory, 2001; Bannai–Kobayashi, Integral structures on p-adic
Fourier theory, 2016.

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Some jet with indicator datum is no more divisible than predicted, at every prime. Glued
lattices at the level primes and the product forms from which
the comparison forms are built. Theta descent of the
comparison forms is an average of products of two kernels. -/
seal Finset.univ Finset.sum Finset.prod

open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Parameters Real Sum

/-- A point γ of G_f supported on the chosen places M and their conjugates, with ϖγ⁻¹ integral,
where ϖ = `AuxPair.genIdele` is the idele generating M. -/
structure DividedLattice {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] (O :
  AuxPair E r n) where
  γ : Gf E n
  mem_supportedOn : γ ∈ Gf.supportedOn n (Set.range O.chosenPlace)
  integral a b : O.genIdele * γ⁻¹.1.1 a b ∈ Ô E

variable {E r n N m a} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m] [Fintype
  a] [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) (s :
  Matrix a N O.chosenModulusSq.ResRing) (L : DividedLattice O)

/-- The reduction of the integral matrix ϖγ⁻¹ modulo M², the square of the product of the chosen
places. -/
noncomputable def DividedLattice.reducedInverse := of fun a b ↦
  O.chosenModulusSq.reduction ⟨_, L.integral a b⟩

section

omit [WeilData E]

/-- For an a×N matrix s over O_E/M², the matrix obtained by stacking s over ϖ·1_N, where ϖ is
the class of the generator `AuxPair.genIdele` of M. -/
noncomputable def DividedSplitting.stackOverGenScalar :=
  s.fromRows (V.genResidue • 1 : Matrix N N _)

/-- The subgroup of GL_r(O_E/M²) of matrices that are 1 modulo M, defined as the stabiliser of the
scalar matrix ϖ·1 (`DividedSplitting.genResidue`) under multiplication. -/
noncomputable def DividedSplitting.congruenceGroup := MulAction.stabilizer
  (GL r O.chosenModulusSq.ResRing) (V.genResidue • 1 : Matrix r r O.chosenModulusSq.ResRing)

/-- L is glued for s: the indicator of Gx = ϖ·inc is the sum over Y ≡ 1 (ϖ) of the indicators of
block conditions on xY, and some invertible K makes ϖG″K vanish off the columns `V.dividedEmb`. -/
structure DividedSplitting.IsGlued where
  indicator_eq_sum (x : Matrix n r O.chosenModulusSq.ResRing) (c : ℂ) : ite (L.reducedInverse * x =
    V.genResidue • inclMatrix _ O.incl) c 0 = ∑ Y : V.congruenceGroup, ite
    ((x * Y.1.1).submatrix (V.ε ∘ inr) id = inclMatrix _ z ∧ V.stackOverGenScalar s *
    (x * Y.1.1).submatrix (V.ε ∘ inl) id = V.stackOverGenScalar s * inclMatrix _ V.fixedEmb) c 0
  exists_cols_eq_zero : ∃ K : GL N O.chosenModulusSq.ResRing, ∀ x, ∀ y ∉ univ.map V.dividedEmb,
    V.genResidue * (L.reducedInverse.submatrix id (V.ε ∘ inl) * K.1) x y = 0

end

attribute [-simp] coe_units_inv Set.Sum.elim_range Sum.elim_inl Sum.elim_inr

variable {L : DividedLattice O} {s : Matrix a N O.chosenModulusSq.ResRing} {b b'} (H :
  V.IsGlued s L) (hb : b * b' = O.b)

include H hb
