import New.Curve.FormalParameter
import Lib.CM.KroneckerLimit.LogTheta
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

/-- If C and G are matrices over Ô with CG = ϖ·1, then some L has ϖγ⁻¹ ≡ G modulo M². -/
lemma DividedLattice.exists_reducedInverse_eq (C G : Matrix n n (Ô E)) (h : C * G = O.genIntAdele •
  1) : ∃ L : DividedLattice O, L.reducedInverse = G.map O.chosenModulusSq.reduction := by
  let c := cutGL (idem_mul_self O.chosenModulusSq.places)
    ⟨C.map (Ô E).subtype, O.genIdele⁻¹.1 • G.map (Ô E).subtype, ?e, mul_eq_one_comm.1 ?e⟩
  case e => ext; simp [← Matrix.map_mul, h, apply_ite, -Subring.coe_subtype]
  have e := idem_mul_star O.chosenModulusSq.disjoint_places_star
  have k : Commute (star c) c := Units.ext (by
    simp [c, cutGL, mul_add, add_mul, smul_smul, e, mul_comm]; ac_rfl)
  refine ⟨⟨⟨star c⁻¹ * c, Units.val_inj.2 (by simp [k.inv_right.eq] : star (_ * c) * 1 * _ = 1)⟩,
    by simp +contextual [Gf.atPlace, c, map_evalAt_cutGL, Units.ext_iff,
    evalAt_star_GL (star_star _), places_levelModulus_false], fun a b ↦ ?_⟩, Matrix.ext fun a b ↦
    reduction_congr _ fun w m ↦ ?_⟩ <;> simp (maxDischargeDepth := 5) [c, cutGL, mul_add, add_mul,
    e, mul_left_comm O.genIdele.1, ← mul_assoc (star _), mul_comm (star _),
    star_mem_Ô, O.genIntAdele.2, add_mem, mul_mem, sub_mem, ite_mem]
  split <;> simp [idem_apply] <;> grind [disjoint_places_star]

/-- For an a×N matrix s over O_E/M², the matrix obtained by stacking s over ϖ·1_N, where ϖ is
the class of the generator `AuxPair.genIdele` of M. -/
noncomputable def DividedSplitting.stackOverGenScalar :=
  s.fromRows (V.genResidue • 1 : Matrix N N _)

omit [Fintype a] in
/-- The level `rowFixingLevel`, formed from the rows of s stacked on ϖ·1 and the columns
`V.fixedEmb`, lies in the principal level at the places of M: its elements are integral and reduce
to 1 at each such place. -/
lemma rowFixingLevel_le_levelOf : rowFixingLevel _ (V.stackOverGenScalar s) V.fixedEmb ≤
  levelOf O.chosenPlace ⊥ := fun _ ⟨k, a, b⟩ ↦ ⟨k, funext fun l ↦
  Units.ext ((reductionK₀_map_modulusResidue ..).symm.trans ((V.genResidue_smul_eq_iff _ id).1
  (by simpa [DividedSplitting.stackOverGenScalar, inclMatrix] using congrArg toRows₂ a.2) l)), b⟩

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

/-- The linear map sending η to the point form (`pointForm`) of the product y·η (`cartanProduct`) at
diag(h₁, h₂)·γ_L, with columns `O.incl` at M and rows ε ∘ inl ∘ `V.fixedEmb` at Q. -/
noncomputable def DividedSplitting.productForm h (y : WeylIndex N O.colsPlus → ℂ) :=
  pointForm (U.block V.ε h * L.γ) (fun _ ↦ inclMatrix_mulVecLin_injective O.incl _)
  (V.fixedEmb.trans (.trans .inl V.toEmbedding)) ∘ₗ cartanProduct V.ε 1 y

omit [Fintype a] in
lemma DividedSplitting.exists_congruenceGroup_inv_eq_one_sub {Y} (h : V.genResidue • Y = 0) : ∃ A :
    V.congruenceGroup, A⁻¹.1.1 = 1 - Y := (IsNilpotent.isUnit_one_sub ⟨2,
  by choose X e using (reduction_surjective _ <| Y · ·)
     simp_all [-e, ← e, ↓← ext_iff, mul_apply, sq, ← map_mul, ↓reduction_levelModulus_eq_zero_iff,
       mul_mul_mul_comm, mul_mem,
       Finset.sum_eq_zero]⟩).elim (⟨⟨·, show _ * _ = _ by simp [*, smul_sub]⟩⁻¹, ·⟩)

/-- For every matrix s modulo M² there is a lattice L glued for s (`DividedSplitting.IsGlued`). -/
lemma DividedSplitting.exists_isGlued : ∃ L, V.IsGlued s L := by
  choose t hs using (reduction_surjective _ <| s · ·)
  obtain ⟨U, -, D, -, P, Q⟩ :=
    isValuationPair_Ohat.top.hermite .inr ((of t).fromRows (O.genIntAdele • 1))
  obtain ⟨L, e⟩ := DividedLattice.exists_reducedInverse_eq (O := O) ((fromBlocks U.1.toBlocks₂₂
    (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) 0 (.diagonal (if · ∈ Set.range z then 1
    else O.genIntAdele))).reindex V.ε V.ε) ((fromBlocks D (-D.submatrix id V.fixedEmb *
    (inclMatrix (Ô E) z)ᵀ) 0 (.diagonal (if · ∈ Set.range z then O.genIntAdele else 1))).reindex
    V.ε V.ε) (by simp +contextual [← mul_inclMatrix, ← U.1.toBlocks₂₂.mul_assoc,
                   inclMatrix_transpose_mul, Matrix.mul_assoc
                   _ _ᵀ, show U.1.toBlocks₂₂ * D = O.genIntAdele • 1 from congr(toRows₂ $P).symm]
                 simp [entrywise, reindex_equiv V.ε, inclMatrix, diagonal_apply, mul_sum])
  apply_fun (·.map O.chosenModulusSq.reduction) at P Q
  simp [map_smul', (Matrix.ext hs : (of t).map O.chosenModulusSq.reduction = s)] at P Q
  refine ⟨L, fun x c ↦ .trans ?_ (Finset.sum_congr rfl fun Y _ ↦ if_congr (P := x.submatrix O.incl
    id = Y⁻¹.1 ∧ L.reducedInverse * x = V.genResidue • inclMatrix _ O.incl) ?_ rfl rfl),
    ((isValuationPair_resRing _).exists_mul_clear_cols s V.dividedEmb).imp fun K h ↦ ?_⟩
  · split_ifs with h <;> simp [h]
    have ⟨Y, f⟩ := V.exists_congruenceGroup_inv_eq_one_sub (Y := 1 - x.submatrix O.incl id)
      (Matrix.ext (by simpa [e, ← V.ε_ι, apply_ite, mul_apply, inclMatrix, diagonal_apply,
      mul_sub, reindex_equiv V.ε] using congrFun₂ h.symm <| O.incl ·))
    simp at f; rw [← f]; norm_cast; simp
  · erw [show ∀ X Y : Matrix N r O.chosenModulusSq.ResRing, V.stackOverGenScalar s * X =
      V.stackOverGenScalar s * Y ↔ D.map O.chosenModulusSq.reduction * X =
      D.map O.chosenModulusSq.reduction * Y by grind [Matrix.mul_assoc, stackOverGenScalar],
      ← Units.mul_eq_one_iff_eq_inv, ← inclMatrix_transpose_mul, ←
      mul_left_inj_of_invertible (m := n) Y.1, smul_mul, ← Matrix.mul_smul,
      (mul_smul_one ..).symm.trans Y.2, Matrix.mul_assoc, L.reducedInverse.mul_assoc]
    generalize x * Y.1.1 = X
    simp +contextual [e, entrywise, reindex_equiv V.ε, ← V.ε_ι, inclMatrix,
      apply_ite O.chosenModulusSq.reduction, diagonal_apply, iff_def, sum_mul, sum_comm]
    grind
  simp [e, ← submatrix_map, reindex_equiv V.ε, mul_apply, -map_apply]
  simp +contextual [↓← mul_apply (M := D.map _), ← Q, Matrix.mul_assoc, h, mul_sum, ← map_mul, sq,
    mul_apply (N := fromRows _ _), mul_left_comm V.genResidue, reduction_levelModulus_eq_zero_iff.2,
    mul_assoc, ← mul_assoc V.genResidue]

end

attribute [-simp] coe_units_inv Set.Sum.elim_range Sum.elim_inl Sum.elim_inr

variable {L : DividedLattice O} {s : Matrix a N O.chosenModulusSq.ResRing} {b b'} (H :
  V.IsGlued s L) (hb : b * b' = O.b)

include H hb

