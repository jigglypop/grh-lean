import Lib.Shimura.Uniformisation.UniformisationExists
import Lib.Shimura.ThetaModuli.ThetaTorus

/-! Known result: Normal generation of sections on abelian varieties, kept under good reduction.
Only degrees that are powers of one integer r are treated here, over a rank-one valuation ring of
the complex numbers. Powers of the sup-norm ball of theta functions are the balls, reduction keeps
the ranks, and no cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
Math. 110 (1988).

Known result: Riemann's theta relations. They are stated here in one variable for the theta
coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
matrix with entries ±1/2. The proof uses Schur orthogonality for the theta group. Source: C.-L.
Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
on abelian varieties, Amer. J. Math. 111 (1989) 65–94.

This file: Riemann's theta relation; largest theta constants; reduction cut out by level points. -/

open Complex Finite LatticeForm Finset Fint Function Module MvPolynomial NNReal NumberField
  PeriodMap Submodule thetaSpace

variable {V E k K : Type} [FinComplexSpace V] {v} [Field E] [CMBase E] {D : PEL E} {g ℓ} (x :
  ThetaTorus D g ℓ V) [Fintype K] (a : K → 𝓞 E) {μ μ' : K → D.T} {w t} (p : K → 𝓞 E × 𝓞 E)

namespace ThetaTorus

attribute [-simp] iInf_neg map_eq_zero map_smul nsmul_eq_mul

noncomputable instance : Module (𝓞 E) D.T := module ⟨_, by
  rintro a ⟨y⟩ h; exact (D.mem_T _).2 fun z k ↦ by simpa [xiForm, ↓star_smul] using
    ((D.mem_T y).1 h (algebraMap E (𝔸f E) (star a) • z) (torsionClass.ker.smul_mem (star a) k))⟩

/-- For pairs p_l = (a_l, b_l) in O_E: ∑ ā_l a_l = r and ∑ ā_l b_l = 0, with r the degree in the
data D. -/
def IsRiemannTuple (D : PEL E) := ∑ l, star (p l).1 * (p l).1 = D.r ∧ ∑ l,
  star (p l).1 * (p l).2 = 0

/-- The family of coefficient pairs, on two copies of the index set, made of (0, second entry of
k_l) on the first copy and of p_l on the second. -/
def doubledCoeffs (k : K → 𝓞 E × _) := Sum.elim (0, k · |>.2) p

/-- For pairs p_k = (a_k, b_k) in O_E, μ_k in T and w in V, the function z ↦ ∏_k θ_{μ_k}(a_k z +
b_k w) on V. -/
noncomputable def thetaProduct (μ : K → _) w z := ∏ k,
  x.thetaCoord (μ k) (x.intAction (p k).1 z + x.intAction (p k).2 w)

attribute [local simp] thetaShift_apply exp_add exp_neg Ideal.Quotient.eq_zero_iff_mem map_eval
  PeriodMap.torsionLift bicharacter periodPoint
  PeriodMap.sub_mem_periodLattice_iff adjoint thetaProduct Valuation.pos_iff canonicalMultiplier
  div_eq_inv_mul mul_pow thetaRanks

/-- The family of pairs in O_E consisting of (1, 0) twice, (c, 1), (1, −c̄), and (a_l, 0) for
every l. -/
noncomputable def _root_.paddingTuple bicharacter := @Sum.elim Bool _ _ (fun _ ↦ (1, 0))
    (Sum.elim (cond · (bicharacter, 1) (1, -star bicharacter)) (a ·, 0))
