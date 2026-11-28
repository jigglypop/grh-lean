import Lib.ClassField.HeckeCharacter.LocalCharacters
import Lib.Weil.DualPair.PairSumNegation

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Rules for theta kernels with data mod m: twists, level action, sums, conjugation. Two
mixed models along isotropic lines: Levi action and Poisson equality of sums. -/

noncomputable section

open NumberField Matrix MvPolynomial ComplexConjugate WeilData Space Weil Std Modulus Fintype
  Function Pi Ideal.Quotient
variable {E : Type} [Field E] [CMType E] {n} {n' n₁ n₂ : Type} [Fintype n]
  [Fintype n'] [Fintype n₁] [Fintype n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

/-- Reduction modulo 𝔪, as a homomorphism from the stabiliser of Ô^n in the finite adelic
unitary group to GL_n(O_E/𝔪). -/
def Modulus.reductionK₀ {E : Type} [Field E] [NumberField E] [IsCMField E] {n : _} [Fintype n]
    (𝔪 : Modulus E) := Kf.map n 𝔪.reduction

omit [WeilData E] in
@[simp] lemma Modulus.factor_reductionK₀ {𝔪 𝔫 h} {k : Kf E n} :
    (reductionK₀ 𝔫 k).1.map (factor h) = (reductionK₀ 𝔪 k).1 := by ext; simp [reductionK₀]

attribute [local simp↓] liftFn_apply disjoint_places_star pairTheta modKernel modDatum smul_comp
  pairSign Equiv.prodSumDistrib

attribute [-simp] θ_apply

seal Space.boxProd realBoxProd

/-- The theta kernel θ^{S,T}_{a,b}[Ψ, P](g, (1, h)) for T = I_{n′} the sum of n′ norms and h a
finite adelic point of its unitary group. -/
abbrev modKernelI Ψ P g h := modKernel S (stdSpace E n') a b 𝔪 Ψ P g (1, h)

/-- The datum Ψ ⊗ vac on Hom(S,T), as an element of 𝒲_f: Ψ, a function on matrices modulo 𝔪,
named at the places dividing 𝔪 and applied to the vacuum. -/
def vacuumDatum Ψ := (⟨(S.hom T).name 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMat)) (vacElem _),
  name_mem_finitePart ..⟩ : finitePart _)

/-- For maps e, f of row and column indices, the ℂ-algebra map of polynomial rings sending the
variable X_(i,r,c) to X_(i,e(r),f(c)). -/
abbrev renameRowsCols {ι a b c d} (e : a → c) (f : b → d) :=
  rename (R := ℂ) (Prod.map (@id ι) (Prod.map e f))

/-- The value θ^{S,T}_{a,b}[Ψ, P](g, h) of the theta kernel as a complex bilinear form in the
function Ψ modulo 𝔪 and the polynomial P. -/
def modKernelBilin g
  h := by apply LinearMap.mk₂ ℂ (modKernel S T a b 𝔪 · · g h) <;> simp [Pi.add_comp]

@[simp] lemma modKernelBilin_apply g h Ψ P : modKernelBilin S T a b 𝔪 g h Ψ P =
  modKernel S T a b 𝔪 Ψ P g h := rfl

/-- For integral finite k in U(S) and k′ in U(T), ω_{a,b}(k, k′) sends the datum (Ψ mod 𝔪, v) to
a(det k′) b(det k)⁻¹ times the datum (x ↦ Ψ(k′⁻¹xk), v), with k, k′ reduced modulo 𝔪. -/
lemma pairWeil_modDatum_Kf k k' Ψ v : pairWeil S T a b ((1, k.1), 1, k'.1) (modDatum S T 𝔪 Ψ v) =
  (a.1 (detFin s' k'.1) * (b.1 (detFin s k.1))⁻¹).1 • modDatum S T 𝔪 (Ψ <|
  (𝔪.reductionK₀ k')⁻¹.1 * · * (𝔪.reductionK₀ k).1) v := by
  erw [pairWeil_integrated_fin, pairWeil_name_of_mem, pairWeil_eq_smul_of_projOn_eq ⊤] <;> simp
  congr with x; simpa using! liftIntegralFn_mul (M := idem 𝔪.places • _) _ _
    (Kf.map _ (.id _) k) (Kf.map _ (.id _) k'⁻¹)

/-- Seesaw identity in the second space: the kernel of (S, T ⊕ V) for characters a, bb′, the
product ΨΨ′ on the two row blocks and PP′, at (g, h ⊕ h′), is θ^{S,T}_{a,b}[Ψ,P](g,h) ·
θ^{S,V}_{a,b′}[Ψ′,P′](g,h′). -/
lemma modKernel_sum_right b' Ψ Ψ' P P' g h h' :
  modKernel S (T.sum V) a (b * b') 𝔪 (fun x ↦ Ψ x.toRows₁ * Ψ'
  x.toRows₂) (renameRowsCols .inl id P * renameRowsCols .inr id P') g (.sum (h, h')) = modKernel S T
  a b 𝔪 Ψ P g h * modKernel S V a b' 𝔪 Ψ' P' g h' := by erw [← theta_boxProd_target signs_comp_refl,
  ← pairWeil_boxProd_target, boxProd_integrated, realBoxProd_polyVector, boxProd_name] <;> aesop

/-- Seesaw identity in the first space: the kernel of (S ⊕ V, T) for characters aa′, b, the
product ΨΨ′ on the two column blocks and PP′, at (g ⊕ g′, h), is θ^{S,T}_{a,b}[Ψ,P](g,h) ·
θ^{V,T}_{a′,b}[Ψ′,P′](g′,h). -/
lemma modKernel_sum_left a' Ψ Ψ' P P' g g' h : modKernel (S.sum V) T (a * a') b 𝔪 (fun x ↦ Ψ
  x.toCols₁ * Ψ' x.toCols₂) (renameRowsCols id .inl P * renameRowsCols id .inr P') (.sum (g, g')) h
  = modKernel S T a b 𝔪 Ψ P g h * modKernel V T a' b 𝔪 Ψ' P' g' h := by erw [← theta_boxProd_source,
  ← pairWeil_boxProd_source, boxProd_integrated, realBoxProd_polyVector, boxProd_name] <;> aesop

/-- The unit of O_E/𝔪 that is the reduction of the chosen element of norm −1 of Ô. -/
def Modulus.normNegOne := Weil.normNegOne.map 𝔪.reduction.1

/-- Negating S conjugates kernels: for some c of modulus one depending only on S and T,
θ^{S⁻,T}_{a⁻¹υⁿ,b⁻¹υ^{n′}}[Ψ′, P̄](g,h) is c times the conjugate of θ^{S,T}_{a,b}[Ψ,P](g,h),
where Ψ′(x) is the conjugate of Ψ(η⁻¹x), η = `Modulus.normNegOne`. -/
lemma exists_modKernel_neg_left : ∃ c, ‖c‖ = 1 ∧ ∀ a b 𝔪 Ψ P g h, conj (modKernel S T a b 𝔪 Ψ P g
  h) = c * modKernel S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') 𝔪 (conj <| Ψ <|
  𝔪.normNegOne⁻¹ • ·) (map conj P) (.neg g) h := by
  peel exists_theta_negSource S T
  simp_intro ..
  rw [← this, map_smul, ← pairWeil_negSource, map_integrated, map_name]; congr!; ext
  all_goals simp [Std.realMap, isVacuum_realVac (ε := 1).4, map_eval, comp_def, negSource,
    ContinuousAddEquiv.mk',
    smul_comm (idem _), mul_smul_comm, apply_dite conj, apply_ite, holCoord_eq, neg_eq_iff_eq_neg,
    ← Int.units_ne_iff_eq_neg, ↓← mem_integralBox, integralBox, stdLattice, Submodule.smul_mem_iff']
  rcongr; exact .symm (map_mul ..).symm

variable {S T a b 𝔪}

open Kronecker Splitting MatMul

attribute [-simp] map_inv₀ inv_mul_cancel₀ Unitary.mul_star_self_of_mem Algebra.smul_mul_assoc
  map_zero

variable {E : _} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [Fintype n']
  [Fintype r] [Fintype r'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit)
  (X : V'.Splitting V Unit)

/-- For lines split off W' and V', the operator from data of Hom(W',V') to data of Hom(W,V):
translate by a rank-one map scaled by a, then take both zero terms; β selects one of two
models. -/
def lineTerm (β : Bool) (a : 𝔸 E) :=
  ite β ((X.homTarget _).zeroTerm ∘L A.sourceTerm _ (a • X.kAdelic)) ((A.homSource _).zeroTerm ∘L
  (X.homTarget _).zeroTerm ∘L ϱ _ (matToVec (a • X.lAdelic * A.lCoord)))

attribute [local simp] pow_add lineTerm sourceTerm removePlanes

attribute [local simp] kAdelic lAdelic iAdelic kCoord lCoord iCoord Space.map_J Splitting.symm
  hom_point_inv_mul_kronecker Splitting.comp mixedTerm conjTranspose_nonsing_inv

attribute [local simp ←] map_inv
