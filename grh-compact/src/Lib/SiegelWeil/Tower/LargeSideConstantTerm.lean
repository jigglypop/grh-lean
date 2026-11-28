import Lib.Weil.MixedModel.EquivariantCoefficients
import Lib.SiegelWeil.Tower.ConstantTerm

/-! Tower property for the constant term of a theta lift along an isotropic line. In the literature
the lifted form is cuspidal, while here it is a character and the data are ramified. The isotropic
orbit survives as a Tate integral, so the constant term is the smaller lift times a factor whose
size is a ratio of Hecke L-values. Source: S. Rallis, On the Howe duality conjecture, Compositio
Math. 51 (1984), Thm I.1.1; unitary case C. Wu, Irreducibility of theta lifting for unitary groups,
J. Number Theory 133 (2013), Prop. 3.1.

This file: Constant term of lifted character equals smaller lift times explicit Hecke L-value
factor. -/

open Complex Fintype MatMul MeasureTheory ProbabilityTheory Real SemilocalField Set Space WeilData
  MeasureTheory.Measure

attribute [-instance] DiscreteUniformity.instDiscreteTopology

attribute [-simp] card_punit card_unique Nat.cast_add θ_apply map_smul

variable {E} [Field E] [CMType E] {μ} (𝔠 : SplitTameChar E μ) (e : ℤ)

/-- The number (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e} |L^S(z, ν)|², for a natural number e. -/
noncomputable def lValueProd S (ν : AutChar E) (e : ℕ) :=
  (∏ᶠ w ∈ S, FinPlace.q w : ℕ) ^ e ^ 2 * ∏ z ∈ .Icc 1 e, ‖ν.L S z‖ ^ 2

/-- For an integer e, the number Π(e): `lValueProd` at e for the character and places of 𝔠 if
e ≥ 0, its inverse at −e if e < 0. -/
noncomputable def lValueProdInt := lValueProd 𝔠.S 𝔠.ν e.toNat / lValueProd 𝔠.S 𝔠.ν (-e).toNat

lemma lValueProdInt_pos : 0 < lValueProdInt 𝔠
  e := by apply_rules [div_pos, mul_pos] <;> simp +contextual [sq_pos_iff,
  ↓finprod_mem_coe_finset, (𝔠.weight_pos _).ne', 𝔠.hasWeight.L_ne_zero, funext_iff, Finset.prod_pos]

variable [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r] [Fintype r'] {s s' t t'}
  {W : Space E n s} {W' : Space E n' s'} {V : Space E r t} {V' : Space E r' t'} {b} [Fintype b] {ν :
  AutChar E} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X]

set_option synthInstance.maxSize 999

local instance : LocallyCompactSpace (maxCompact E t) := inferInstance
