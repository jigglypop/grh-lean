import Lib.SiegelWeil.SingularForms.AdaptedHom
import Lib.Weil.DualPair.KernelDecay

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Fourier coefficients of theta lifts as periods over stabilisers (known result; see
Lib.Shimura.ComplexTheta.PeriodVanishing).

This file: Real mixed model of an adapted splitting; slices factor into real and finite parts.
Mixed-model terms of a theta kernel: equivariance, moderate growth, integrability for onto data.
Fourier coefficient of a theta lift as sum over frames, unfolded by Witt. -/
seal Finset.univ Finset.sum Finset.prod

section

open Matrix NumberField WeilData Space Splitting Prod MatMul Heisenberg IsVacuum
variable {E} [Field E] [CMType E] [WeilData E] {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p]
  {s s₀} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {t} (h : D.IsAdapted 1 t)

@[simp] lemma scaleIdele_ne_zero v : (scaleIdele E).1.1 v ≠ 0 := Units.ne_zero _

include h

lemma eq_of_integrated_zeroTerm_eq {v u} (e : ∀ f, V₀.integrated v (D.zeroTerm (V.projReal f)) =
  V₀.integrated u (D.zeroTerm (V.projReal f))) :
  v = u := sub_eq_zero.1 (eq_zero_of_modelInner_self (by
  obtain ⟨⟨⟩, _⟩ := h.mixedTerm_omega_vacElem,
    V₀.dataInner_integrated (v - u) (v - u) V₀.vacElem V₀.vacElem, e V.vacElem
  simp_all [-sub_eq_zero, ← mixedTerm_zero, vacuumFn]))

attribute [local simp↓] realVec_realMatrix_mulVec integrated_realHeisOp mixedTerm fst_sum
  conjTranspose_nonsing_inv adelicHeis star_mulVec_dotProduct

/-- The mixed Schrödinger–Fock model at the real places of a splitting D whose frames, in the
basis t, are orthonormal at infinity and integral. -/
@[local simp] noncomputable def Space.Splitting.IsAdapted.mixedModel :
    MixedModel (realSigns E s) (realSigns E s₀) (InfinitePlace E × p) := by
  choose T e using by simpa using h.exists_real_zeroTerm isMixedLaw_mixedTerm
  use realMatrix (D.lAdelic * t⁻¹.1ᴴ), realMatrix (D.kAdelic * t.1), realMatrix D.iAdelic,
    (T.comp <| realHeisOp <| realMatrix (D.lAdelic * t⁻¹.1ᴴ) *ᵥ ·), ⟨realMatrix (t.1ᴴ * D.lCoord),
    realMatrix _, realMatrix (t⁻¹.1 * D.kCoord), fun y ↦ Function.Injective.of_ker realVec (by
    simp_all [realVec, funext_iff])
    (by simpa [↓map_add] using! congr($D.symm.sum_frame_mul_coord_eq_one *ᵥ _))⟩
  all_goals intros; apply eq_of_integrated_zeroTerm_eq h
  erw [← (by simpa using (adelicSum E (n := p) 1).2 ⟨·, 0⟩ ⟨·, 0⟩ :)]
  simpa [← e, -Rep.mul] using fun _ ↦ D.isMixedLaw_mixedTerm (t⁻¹.1ᴴ *ᵥ _) (D.lAdelic *ᵥ t⁻¹.1ᴴ *ᵥ
    _ + D.iAdelic *ᵥ _ + D.kAdelic *ᵥ t.1 *ᵥ _) _
  simpa [← e] using h.omega_projReal_of_isMixedLaw isMixedLaw_mixedTerm _

end

namespace Space.Splitting

open Complex Matrix ENNReal ContinuousLinearMap MeasureTheory MatMul
variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₀ p} [Fintype n] [Fintype n'] [Fintype n₀] [Fintype p] {s s' s₀} {S : Space E n s} {S₀ :
  Space E n₀ s₀} (D : S.Splitting S₀ p) (T : Space E n' s') (a b f g γ) (x : Matrix n' p E) (h)

/-- For split S and a rational matrix x, the term θ((ω_{a,b}(g,h)f)[x_T⁻¹x]) of the theta
kernel, x_T the point of T, [·] being the mixed model along the isotropic subspace spanned by k. -/
noncomputable def thetaTerm :=
  θ _ (D.sourceTerm T (T.x⁻¹.1 * x.map toAdele) (pairWeil S T a b (g, h) f))

/-- The property that h ↦ Σ_x |θ((ω_{a,b}(g,h)f)[x_T⁻¹x])·y(h)|, summed over rational matrices x,
has finite integral over [U(T)]; by default y = 1. -/
abbrev HasIntegrableTerms (y : _ → ℂ :=
  fun _ ↦ 1) := ∫⁻ h, ∑' x, ‖(delta% D.thetaTerm T a b f g x h) * y h‖ₑ ∂T.quotMeasure < ⊤

variable {E n n₀ : _} {m} {p : _} [Field E] [CMType E] [H : WeilData E] [Fintype n] [Fintype n₀]
  [Fintype m] [Fintype p] {s s₀ : _} {t} {W : Space E n s} {W₀ : Space E n₀ s₀} (D :
  W.Splitting W₀ p) {V : Space E m t} {a b f g : _} {y} (hi : D.HasIntegrableTerms V a b f g y)

/-- What acts on columns acts on frames. -/
instance (priority := low) {M R} [Monoid M] [MulAction M (m → R)] : MulAction M (Matrix m p R) :=
  (Equiv.piComm _).mulAction M

include hi
