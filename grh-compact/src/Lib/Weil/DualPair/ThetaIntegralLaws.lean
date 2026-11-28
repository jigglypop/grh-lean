import Lib.Weil.DualPair.TwoLineTerms
import Lib.Weil.DualPair.FourierCoefficient

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Name for the real slice of a datum in the mixed model. Real part of the slice at an
isotropic line in the constant term. Basic laws of theta integrals: equivariance, linearity,
automorphy, boundedness for full-rank data. -/

open Matrix MeasureTheory Space CompactlyCoherentSpace
variable {E : Type} {n} {n'} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s)
  (T : Space E n' s') {v} [SemilocalField F] {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ}
  {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)} (r : ReadsAt A π) (𝔠 : SplitTameChar E μ)

omit [WeilData E] in
lemma atPlaces_star {P} (g : Gf E n) : (g.1.1.map ((evalPlaces P).comp (starRingEnd _)))ᵀ =
  (atPlaces P g⁻¹).1 ∧ g.1.1.map (evalPlaces P) = (atPlaces P g).1 :=
  ⟨congr(map $(_root_.U.inv_val_eq_conjTranspose g) (evalPlaces P)).symm, rfl⟩

instance : Nontrivial (LocProd 𝔠.S) := Pi.nontrivial_at 𝔠.nonempty.coe_sort.some

variable {S} {T} {α : AutChar E} {β : AutChar E} {f : 𝒮 (S.hom T)} {g : Gf E n} {h : Gf E n'}

lemma thetaIntegral_pairWeil p g : thetaIntegral S T α β (pairWeil S T α β p f) g =
  thetaIntegral S T α β f (g * p.1) :=
  by simpa [lift] using! ((pairThetaKer ..).swap.lift_equivariant (isAutomorphic_const _ 1) ..).symm
