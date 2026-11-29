import New.Exchange.SquareLawFourier
import Lib.Weil.CompactLift.RallisFormula
import Lib.Cohomology.Etale.TestRings
import New.Seesaw.GradingsOfY
import New.Columns.ChainValuation
import New.Exchange.GridModuli

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Integral branching pairing for interlacing weights; definite periods as class sums, norm
bound. Names for spaces, characters, levels, lifts and descents on the two grids. -/

noncomputable section

open Matrix Finset Fintype PolyRep Space Real
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {κ κ' e e'}

attribute [local grind] hcParameter diagramWeight_apply Ioo_eq_empty

namespace Data

variable {P} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b} (c :
  Bool) (l : ℕ) (n : Type) [Fintype n]

/-- The hermitian space at node (i, j) of grid z, offset o: for o = 0, Y_j at (0, j) in V and Y₀
⊕ ⟨1⟩ at (0, 0) in Z; for o > 0, at (0, 0) the opposite of that for o − 1; otherwise
`signedSpace`. -/
def gridSpace : ∀ o z i j, Space D.E _ (D.gridSigns z o i j)
  | 0, true, 0, 0 => ((D.spaceY 0).sum (signedSpace ..)).reindex (.refl _) D.gridSigns_zero.symm
  | 0, false, 0, j => D.spaceY j | _ + 1, _, 0, 0 => (gridSpace ..).neg | _, _, _, _ =>
    signedSpace ..

/-- The pair of kernels `kernelPair` for the parameter and signs at the node (i, j) of grid
z. -/
def gridKernel z i j := kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j)

/-- The forms on the unitary group of the node (a, b) of grid z whose type has the doubled
parameter −`Data.gridParam`. -/
abbrev GridForm z a b := (gridSpace ..).Form (D.gridKernel z a b true)

/-- The character μ⁰_{l+1} ϑ^{l+1} υ^⌊|n|/2⌋ if c is true, and the untwisted μ⁰_{l+1} υ^⌈|n|/2⌉
if c is false. -/
def gridChar := D.liftChar (bif c then ϑ.pow (l + 1) else .one) (l + 1) *
  WeilData.upsilonU1 ^ ((Fintype.card n + (!c).toNat) / 2)

/-- The family ω_w^{l+1} ϑ_w^{l+1} of residue field characters if c is true, ω_w^{l+1}
otherwise: the tame part of μ_{l+1}⁰ϑ^{l+1}, respectively μ_{l+1}⁰. -/
abbrev gridTamePart := D.liftTamePart (bif c then ϑ.pow (l + 1) else .one) (l + 1)

/-- The order of the general linear group over the residue ring of `Data.triangleModulus`, of the
rank of the space at node (0, n) of grid z. -/
abbrev triangleOrder z ϑ n := Fintype.card (GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResRing)

/-- Nodes of the two grids: triples (z, a, b), standing for the space V_{a,b} if z is false and
Z_{b,a} if z is true. -/
abbrev Node := Bool × ℕ × ℕ

/-- The basis index set `Data.GridIndex` of the grid node p = (z, i, j). -/
abbrev NodeIndex (p : Node) := D.GridIndex p.1 p.2.1 p.2.2

/-- The level at node p, inside GL over O_E/𝔟Q, 𝔟 the b₁-th power of the product of the chosen
places: trivial at (false, 0, b), else the kernel of reduction modulo 𝔟. -/
def nodeLevel p := if !p.1 ∧
  p.2.1 = 0 then ⊥ else (GeneralLinearGroup.map (n := D.NodeIndex p) (reduceToTriangle ϑ true)).ker

/-- The index of the level `Data.nodeLevel` at node (a, b) of grid z in the general linear group,
as a complex number. -/
abbrev levelIndex z a b := ((nodeLevel ϑ (z, a, b)).index : ℂ)

lemma isConjKernelPair_gridKernel (h : i ≤ D.m ∧ j ≤ D.m) : IsConjKernelPair (D.gridKernel z i j) :=
  isConjKernelPair_kernelPair (d := false) (D.hasGap_gridParam · .. |>.mono
  (by grw [gapThreshold, card_gridIndex_le _ h]; simpa using D.le_of_hasLogBound))

instance gridChar_hasWeight : (gridChar ϑ c l n).HasWeight (D.gridWeight c l n)
  (gridTamePart ϑ c l) := D.hasWeight_liftChar.mul_upsilonU1_pow _

/-- For j ≤ m, the space Z_{j,j} equals the orthogonal sum of V_{j,j} and the standard line of
sign (−1)^j, with the basis relabelled by the bijection `Data.gridDiagEquiv`. -/
lemma gridSpace_diag h : D.gridSpace 0 _ j j =
  ((gridSpace ..).sum (signedSpace ..)).reindex _ (D.gridDiagEquiv_spec h) := by
  cases j; rfl
  exact signedSpace_eq_reindex _
    (Units.ext ((fromBlocks_diagonal ..).trans (by simp; congr with ⟨⟩ <;> rfl)))

variable {ϑ}

/-- The descent of forms from node (a, b + 1) to node (a, b) of grid z, with the indicator of
the matrix y modulo 𝔪 = `Data.gridModulus` as finite datum. -/
def descentMove (y : Matrix (D.GridIndex z a (b + 1)) (D.GridIndex z a b) (gridModulus ϑ).ResRing) :
  D.GridForm z a (b + 1) →ₗ[ℂ] D.GridForm z a b
  := modDescent _ _ (gridChar ϑ (!z) b) (D.gridHarmonic 0 false (!z) b ..) (Pi.single y 1) ..

/-- The lift of forms from node (a, b) to node (a + 1, b) of grid z, with the indicator of the
matrix y modulo 𝔪 as finite datum. -/
def liftMove (y : Matrix (D.GridIndex z (a + 1) b) (D.GridIndex z a b) (gridModulus ϑ).ResRing) :
  D.GridForm z a b →ₗ[ℂ] D.GridForm z (a + 1) b
  := modLift _ _ (gridChar ϑ z a) (D.gridHarmonic 0 true z a ..) (Pi.single y 1) ..

variable {P : _} (D : Data P) (ϑ : D.TameChar)

end Data

