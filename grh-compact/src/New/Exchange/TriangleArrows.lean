import New.Exchange.OneSquare
import New.Exchange.CostOfSquares

/-! Injectivity and norm of a chain of theta lifts. The chain of m theta lifts from U(Y_0) to the
definite U(Y_m), mostly outside the range of Rallis's formula, is injective at level g, and on rows
its Gram determinant is the product of the determinants of m Hecke-type operators times a power of
one scalar that costs little height at the chosen twists. Norm and injectivity of one cuspidal theta
lift, also below Weil's range, are known. Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil
formula and Rallis inner product formula (Thm 1.3), 2014; Bruinier–Funke, Injectivity of the
Kudla–Millson lift, 2010; He, Compositions of theta correspondences, 2005.

Set-up for this proof: general results applied to the objects of this proof.

This file: The lifts and descents of the data form a triangle with two laws. -/

noncomputable section

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap


open WeilData Space Modulus ComplexInnerProductSpace
variable {E N N'} [Field E] [CMType E] [WeilData E] [Fintype N] [Fintype N'] {s s'}
  (S : Space E N s) (T : Space E N' s') {I} {a : I → _} {P} (D : Data P) (z ϑ i n)

/-- The linear isometry from forms of parameter l on S to forms of parameter l on the opposite
space, by the identification of the two unitary groups. -/
def formNegEquiv l : S.Form (typeKernel l s) ≃ₗᵢ[ℂ] S.neg.Form (typeKernel l _) := .symm
  (LinearEquiv.isometryOfInner
  (.ofEq _ _ (.symm (SetLike.ext ((isForm_neg_iff_and_integral_neg S _).1 _))) ≪≫ₗ .ofSubmodule'
  (.funCongrLeft ℂ ℂ G.neg.1) _) fun _ _ ↦ .symm ((isForm_neg_iff_and_integral_neg S _).2 _))

namespace Data

seal U w Int.add instInv

/-- The space of forms on the hermitian space at position (i, n) of the triangle whose type has
the doubled parameter `Data.gridParam` z i 0 n. -/
abbrev TriForm := (D.gridSpace i ..).Form (typeKernel (D.gridParam z i 0 n) _)

/-- The theta lift from forms at node (0, n) to node (0, n+1) of grid z, offset i, with
characters `Data.gridChar` of index n+i, harmonic `Data.gridHarmonic`, and indicator of the standard
inclusion modulo `Data.triangleModulus`. -/
def triLift : D.TriForm z i n →ₗ[ℂ] D.TriForm z i (n + 1) := modLift _ _ (gridChar ϑ (!z) (n + i))
  (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))
  (inclusionDatum (triangleModulus z ϑ).ResRing) ..

/-- For each i, the linear isometric isomorphism from forms at (0,0) to forms at (i,0), composed
of i passages to the opposite hermitian space. -/
def triNegEquiv : ∀ i, D.TriForm z 0 0 ≃ₗᵢ[ℂ] D.TriForm z i 0 := Nat.rec (.refl ..) fun _ ↦
  (·.trans (formNegEquiv ..))

/-- The space of forms at the base corner of the triangle: forms of level g on Y₀ if z is false,
forms fixed by principal level `Data.gridLevelGen` if true. -/
def triBase : Submodule ℂ (D.TriForm z 0 0) :=
  levelSpace (formRep ..) (z.rec D.chosenLevel (principalLevel _ D.gridLevelGen))

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-- For some descents d, the lifts `Data.triLift`, the orders `Data.triangleOrder`, the cost
`Data.CostsSquares` and the embeddings of `Data.triBase` in the forms at (i, 0) form a triangle
`IsTriangle` of size m; the cost bound and second law are asserted for z false only. -/
axiom exists_isTriangle : ∃ d, IsTriangle D.m (D.triangleOrder z) D.CostsSquares (D.triLift z) d
    (fun i ↦ (D.triNegEquiv z i).toLinearIsometry.comp (D.triBase z).subtypeₗᵢ) (z = false)
