import Lib.General.Geometry.Lefschetz
import Lib.LocalGL.Iwahori.ExponentOfLabel
import Lib.GaloisRep.Main.AttachedDefs
import Lib.Adelic.CuspForms.WeightParameter

/-! Known result: Transfer of eigensystems between inner forms of a unitary group differing at a
real place. It is shown here only that the Hecke eigensystem of a definite form occurs, in each
Hodge weight, on the variety for signature (1, n-1), for n odd and with a cuspidal type at one split
place. The proof compares two finite counts, without stabilisation. Source: Harris and Labesse,
Conditional base change for unitary groups, Asian J. Math. 8 (2004), Thm 2.1.2; Labesse, Changement
de base CM et séries discrètes (2011), Thm 5.4; count as in Goresky and MacPherson, The topological
trace formula (2003), and Shimura, On the trace formula for Hecke operators, Acta Math. 132 (1974).

Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation (known
result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Simple trace formula: Hecke trace on a definite group; non-elliptic terms vanish (known
result; see Lib.Shimura.TraceFormula.MarkedEqDefinite).

This file: Regular test function with cuspidal type that does not kill the given vector. Eigensystem
of a definite form occurs in each Hodge weight for signature (1,n-1). Lagrangians exist; PEL data
with odd theta group, good at the safe places. -/
seal Finset.univ Finset.sum Finset.prod

section

open NumberField Matrix Polynomial Submodule Set Subgroup Valued Fin Finset Fintype LinearMap
variable {E} [Field E] [NumberField E] [IsCMField E] {a 𝔑 W} [AddCommGroup.{0} W] [Module ℂ W]

/-- w₀ ≠ w₁, w₁ ∣ 𝔑, w̄₀, w̄₁ ∤ 𝔑; through `conjAtSplit`, K(𝔑) at w₀ lies in J ≤ GL_n(O_w₀),
at w₁ in I₁; χ satisfies `IsCuspidalType`; J acts on v ≠ 0 by χ, GL_n(O_w₁) trivially. -/
structure IsTestVector 𝔑 (π : Representation ℂ (GL (Fin a) (𝔸f E)) W) (v : W) (w₀ w₁ :
  SplitFinPlace E) {J} χ where
  places : w₀ ≠ w₁.1 ∧ 𝔑 ∉ (star w₀.1).1 ∧ 𝔑 ∈ w₁.1.1 ∧ 𝔑 ∉ (star w₁.1).1
  level₀ : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₀) ≤ J ∧ J ≤ Kw _ _
  isCuspidalType : IsCuspidalType J χ
  level₁ : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₁) ≤ proIwahori
  ne_zero : v ≠ 0
  mem_levelSpace : v ∈ levelSpace (π.comp (conjAtSplit _)) J χ
  fixed : v ∈ levelSpace (π.comp (conjAtSplit w₁)) (Kw ..)

attribute [-simp] univ_val_map

end

open NumberField InfinitePlace FractionalIdeal Algebra Ideal Nat AddSubgroup QuadField Quotient

attribute [local simp] xiForm map_ofNat RingOfIntegers.ext_iff mul_sub AddChar.map_sub_eq_div
