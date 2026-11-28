import Lib.Adelic.CuspForms.ClassReps
import Lib.Shimura.HeckeTower.WildType
import Lib.GaloisRep.Main.AttachedDefs

/-! Known result: Density of algebraic vectors, congruences to supercuspidal types, and limits of
eigensystems. For definite unitary groups, a form is an l-adic uniform limit of forms with very
different weight gaps at some embeddings and a prescribed character on the level, such as a wild
type. There is no completed cohomology here, and there are no congruences modulo powers of l.
Source: M. Emerton, V. Paškūnas, On the density of supercuspidal points of fixed regular weight, J.
Éc. polytech. Math. 7 (2020); J. Fintzen, S. W. Shin, Congruences of algebraic automorphic forms and
supercuspidal representations, Camb. J. Math. 9 (2021); Kaplansky, Proc. AMS 1 (1950).

Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form). The form
here is for scalar-valued functions on a compact space over an ultrametric normed field. A
continuous function that agrees with some member of a subspace on each level set of the subspace's
multipliers lies in the closure of the subspace. Source: Dieudonné 1944; Kaplansky, The Weierstrass
theorem in fields with valuations (1950); module form as in Prolla, Approximation of Vector Valued
Functions (1977) and Topics in Functional Analysis over Valued Division Rings (1982).

This file: Ultrametric Stone-Weierstrass for modules; density of matrix coefficients of lacunary
weights. The l-adic model of an algebraic modular form: weight moved to l. Chebotarev uniqueness: a
Hecke system determines the trace of attached representations. A form is an l-adic uniform limit of
typed forms with free weights. -/

noncomputable section

attribute [-instance] Finite.of_subsingleton

open Module Finset IsUltrametricDist Matrix MvPolynomial Submodule Fintype ContinuousMap Classical
variable {X k : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [NormedField k]
  [IsUltrametricDist k]

attribute [local simp] hom_bind₁ RingHom.map_det Finsupp.weight_eq_sum Finsupp.degree_eq_sum
  closedBall_openAddSubgroup minor

open RingHomClass IntermediateField Polynomial Filter Topology Metric Units
variable {E n : Type} [Field E] [CMType E] [Fintype n] {l} [Fact l.Prime] [PadicIso l] (κ κ' :
  Weight E)

variable {ℓ} [ThePrime ℓ] {E n : _} {H} [Field E] [EmbeddedNumberField E] [Fintype n] [Group H]
  [TopologicalSpace H] {P : FinPlace E → _} {j} {ρ : H →* GL n (PadicAlgCl ℓ)}

open NumberField IsCMField Kronecker Set RingHom
variable {E : Type} [Field E] [CMType E] {N} {l : _} [Fact l.Prime] [PadicIso l] (κ : _) (w :
  FinPlace E) (hw : _ ≠ w) (g : GL (Fin N) (LocField w))

attribute [local fun_prop] Continuous.if_const

attribute [local simp] mulIndicator
