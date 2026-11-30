import Main
import Gear.RHBridge
import Gear.PD.HexaBridge
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# BSD `Rem₅` Zero-Gear Cut Bridge & Unconditional 6-Way Hub Closure (`Gear.BSDBridge`)

Wires the first post-GRH Millennium target (**Birch–Swinnerton-Dyer `Rem₅`**) and the complete
6-way Zero-Gear Hub (`Gear.PD.HexaBridge`) onto the zero-axiom `Main` GRH kernel:

1. **Unconditional 6-Way Zero-Gear Hub Closure** (0 hypotheses, 0 custom axioms):
   * `main_h1_closure`: unconditionally discharges the Báez-Duarte closure input
     `χL ∈ closure (span ℝ (ρL '' {a | Squarefree a}))` from `Main.riemannHypothesis`.
   * `main_gear_model_hexa_complete`: unconditionally closes all 6 slots of
     `gear_model_hexa_of_zeroGearSeam` using only `[propext, Classical.choice, Quot.sound]`.
2. **BSD `Rem₅` Removable-Singularity Cut Equivalence** (`bsd_remHom5_iff`):
   * `ThroughZeroGear (remHom₅ L V r c) ↔ analyticOrderAt L 1 = r ∧ ∃ U analytic, U 1 = c * V 1 ∧ L = (s - 1)^r * U`.
3. **Real Classical Dirichlet `L`-Function Rank-0 Witness** (`main_dirichletL_throughZeroGear_remHom5`):
   * For every nontrivial Dirichlet character `χ : DirichletCharacter ℂ N`, uses 0-axiom
     `Main.LFunction_ne_zero_of_half_lt_re` at `s = 1` to prove unconditionally that
     `χ.LFunction 1 ≠ 0`, `ThroughZeroGear (remHom₅ χ.LFunction V 0 (χ.LFunction 1 / V 1))`, and
     `analyticOrderAt χ.LFunction 1 = 0`.
4. **Algebraic Gear `L`-Polynomial Lifting (`gearLPoly r = (X - 1)^r`)**:
   * Ported from `PrincipiaDiscreta.Ch2.MillenniumGearLifting` §5 (`bsd_gear_lifting`) and linked
     directly to `ThroughZeroGear (remHom₅ (fun s => (s - 1)^r) (fun _ => 1) r 1)` for every `r : ℕ`.
5. **Classical Elliptic Curve Rank-BSD Exact Cut Equivalence** (`EllipticBSD`):
   * Ported from `PrincipiaDiscreta.ClassicalDefs.Elliptic` (`WeierstrassCurve ℤ`, `IsLFunction`,
     `analyticRank`, `algebraicRank`, `RankStatement`).
   * Proves `elliptic_rankStatement_iff_exists_throughZeroGear_remHom5`:
     `RankStatement E ↔ ∃ L, IsLFunction E L ∧ ∃ c ≠ 0, ThroughZeroGear (remHom₅ L (fun _ => 1) (algebraicRank E) c)`.
   * Explicitly separates these proved zero-axiom bridges from the open classical BSD conjecture
     for general elliptic curves `E / ℚ`.

Zero custom axioms; zero `sorry`.
-/

noncomputable section

namespace Gear.BSDBridge

open Complex Filter Topology MeasureTheory Polynomial
open Gear.PD.OriginGearHub
open Gear.PD.Ch2.RH Gear.PD.Ch2.RH.SeamResidue
open Gear.PD.Ch2.HexaReduction
open Gear.PD.HexaBridge

/-! ## 1. Unconditional 6-Way Zero-Gear Hub Closure (0 Hypotheses, 0 Custom Axioms) -/

/-- Unconditional Báez-Duarte closure `χL ∈ closure (span ℝ (ρL '' {a | Squarefree a}))`,
discharged directly from zero-axiom `Main.riemannHypothesis` via `h1_iff_zeroGearSeam`. -/
theorem main_h1_closure :
    Gear.PD.Ch2.HexaReduction.χL ∈
      closure (Submodule.span ℝ (Gear.PD.Ch2.HexaReduction.ρL '' {a : ℕ | Squarefree a}) :
        Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν)) :=
  h1_iff_zeroGearSeam.mpr Gear.RHBridge.main_throughZeroGear_remHom1

/-- Unconditional convergence of the `HexaReduction` prime-tower distance `infDist χL (W K) → 0`. -/
theorem main_tendsto_hexa_infDist_zero :
    Tendsto (fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL
      (Gear.PD.Ch2.HexaReduction.W K : Set (Lp ℝ 2 Gear.PD.Ch2.HexaReduction.ν))) atTop (𝓝 0) :=
  tendsto_infDist_W main_h1_closure

/-- **Unconditional 6-Way Zero-Gear Hub Closure** (`main_gear_model_hexa_complete`):
discharges the sole remaining hypothesis `ThroughZeroGear remHom₁` of
`gear_model_hexa_of_zeroGearSeam` using zero-axiom `Main.riemannHypothesis`, closing all 6 slots
of the concrete Zero-Gear Hub model with ONLY `[propext, Classical.choice, Quot.sound]`. -/
theorem main_gear_model_hexa_complete :
    (RiemannHypothesis ∧ ThroughZeroGear Gear.PD.HexaBridge.remHom₁ ∧ Tendsto dK atTop (𝓝 0) ∧
      Tendsto (fun K => Metric.infDist Gear.PD.Ch2.HexaReduction.χL
        (Gear.PD.Ch2.HexaReduction.W K : Set _)) atTop (𝓝 0)) ∧
    GearModelFiveBlocks :=
  gear_model_hexa_of_zeroGearSeam Gear.RHBridge.main_throughZeroGear_remHom1

/-! ## 2. BSD `Rem₅` Removable-Singularity Cut Equivalence -/

/-- Exact Zero-Gear Hub characterization of the BSD cancellation residual `remHom₅`:
for `L, V` analytic at `1` with `c ≠ 0` and `V 1 ≠ 0`, `remHom₅ L V r c` factors through `X₀`
iff `ord_{s=1} L = r` and `L(s) = (s - 1)^r U(s)` with `U` analytic at `1` and `U(1) = c V(1)`. -/
theorem bsd_remHom5_iff {L V : ℂ → ℂ} {c : ℂ} {r : ℕ}
    (hL : AnalyticAt ℂ L 1) (hV : AnalyticAt ℂ V 1) (hc : c ≠ 0) (hV1 : V 1 ≠ 0) :
    ThroughZeroGear (remHom₅ L V r c) ↔
      analyticOrderAt L 1 = (r : ℕ∞) ∧
        ∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧ U 1 = c * V 1 ∧ ∀ s, L s = (s - 1) ^ r * U s := by
  constructor
  · intro h
    have hlim : Tendsto (Rem₅ L V r c) (𝓝[≠] (1 : ℂ)) (𝓝 0) :=
      (QuotientAddGroup.eq_zero_iff _).1 ((residueHom_through_iff _).1 h)
    obtain ⟨U, hU, hU1, hfac, hord, -⟩ := bsd_hexa_reduction hL hV hc hV1 hlim
    exact ⟨hord, U, hU, hU1, hfac⟩
  · rintro ⟨-, U, hU, hU1, hfac⟩
    rw [remHom₅, residueHom_through_iff, QuotientAddGroup.eq_zero_iff]
    show Tendsto (Rem₅ L V r c) (𝓝[≠] (1 : ℂ)) (𝓝 0)
    have hVlim : Tendsto V (𝓝[≠] (1 : ℂ)) (𝓝 (V 1)) :=
      hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpow : ∀ s : ℂ, s ≠ 1 → (s - 1) ^ r ≠ 0 := fun s hs => pow_ne_zero r (sub_ne_zero.mpr hs)
    have hlim := ((hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div hVlim hV1).sub_const c
    rw [hU1, mul_div_cancel_right₀ c hV1, sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hne
    rw [Pi.div_apply, Rem₅, hfac s, mul_div_mul_left _ _ (hpow s hne)]

/-! ## 3. Real Classical Dirichlet `L`-Function Rank-0 Witness (0 Custom Axioms) -/

/-- Unconditional nonvanishing `L(1, χ) ≠ 0` for every nontrivial Dirichlet character `χ ≠ 1`,
from zero-axiom `Main.LFunction_ne_zero_of_half_lt_re`. -/
theorem main_dirichletL_one_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ.LFunction 1 ≠ 0 :=
  LFunction_ne_zero_of_half_lt_re N χ 1 (by norm_num) (Or.inl hχ)

/-- Every nontrivial Dirichlet `L`-function `L(s, χ)` is entire, hence analytic at `s = 1`. -/
theorem dirichletL_analyticAt_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    AnalyticAt ℂ χ.LFunction 1 :=
  Differentiable.analyticAt (fun s => DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ)) 1

/-- **Classical Dirichlet `L`-Function Rank-0 BSD Cut Witness (`Rem₅`)**:
for every nontrivial Dirichlet character `χ` and every analytic nonvanishing normalizing factor
`V` at `s = 1`, the BSD cancellation homomorphism `remHom₅ χ.LFunction V 0 (L(1, χ) / V 1)`
factors unconditionally through the Zero-Gear Hub `X₀` (`ThroughZeroGear`), and
`analyticOrderAt χ.LFunction 1 = 0`. -/
theorem main_dirichletL_throughZeroGear_remHom5 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {V : ℂ → ℂ} (hV : AnalyticAt ℂ V 1) (hV1 : V 1 ≠ 0) :
    ThroughZeroGear (remHom₅ χ.LFunction V 0 (χ.LFunction 1 / V 1)) ∧
      analyticOrderAt χ.LFunction 1 = 0 := by
  have hL : AnalyticAt ℂ χ.LFunction 1 := dirichletL_analyticAt_one χ hχ
  have hL1 : χ.LFunction 1 ≠ 0 := main_dirichletL_one_ne_zero χ hχ
  have hc : χ.LFunction 1 / V 1 ≠ 0 := div_ne_zero hL1 hV1
  have hiff := bsd_remHom5_iff (r := 0) hL hV hc hV1
  have hright : analyticOrderAt χ.LFunction 1 = (0 : ℕ∞) ∧
      ∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧ U 1 = (χ.LFunction 1 / V 1) * V 1 ∧
        ∀ s, χ.LFunction s = (s - 1) ^ 0 * U s := by
    refine ⟨?_, χ.LFunction, hL, (div_mul_cancel₀ _ hV1).symm, fun s => by simp⟩
    exact hL.analyticOrderAt_eq_natCast.mpr
      ⟨χ.LFunction, hL, hL1, Eventually.of_forall fun s => by simp⟩
  exact ⟨hiff.mpr hright, hright.1⟩

/-- Specialization to `V ≡ 1`: `ThroughZeroGear (remHom₅ χ.LFunction (fun _ => 1) 0 (L(1, χ)))`. -/
theorem main_dirichletL_unit_throughZeroGear_remHom5 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ThroughZeroGear (remHom₅ χ.LFunction (fun _ => 1) 0 (χ.LFunction 1)) ∧
      analyticOrderAt χ.LFunction 1 = 0 := by
  simpa using main_dirichletL_throughZeroGear_remHom5 χ hχ analyticAt_const one_ne_zero

/-! ## 4. Algebraic Gear `L`-Polynomial Lifting (`Ch2_MillenniumGearLifting` §5) -/

/-- Rank-`r` gear `L`-polynomial `L_r(X) = (X - 1)^r`: interpolates the count `(p - 1)^r` of
nonzero closed phases across every prime gear `ℤ/p`. -/
def gearLPoly (r : ℕ) : ℤ[X] := (X - C 1) ^ r

theorem gearLPoly_eval (r : ℕ) (x : ℤ) : (gearLPoly r).eval x = (x - 1) ^ r := by
  simp [gearLPoly]

/-- Hub vanishing order: `L_r` vanishes to exact order `r` at the hub `X = 1`. -/
theorem gearLPoly_rootMultiplicity (r : ℕ) : (gearLPoly r).rootMultiplicity 1 = r :=
  Polynomial.rootMultiplicity_X_sub_C_pow 1 r

theorem natCard_units_pow (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Nat.card (Fin r → (ZMod p)ˣ) = (p - 1) ^ r := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, Nat.card_fin]

/-- At every prime gear `ℤ/p`, `L_r(p) = #(Fin r → (ℤ/p)ˣ) = (p - 1)^r`. -/
theorem gearLPoly_eval_prime {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (gearLPoly r).eval (p : ℤ) = (Nat.card (Fin r → (ZMod p)ˣ) : ℤ) := by
  have := Fact.mk hp
  rw [gearLPoly_eval, natCard_units_pow, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]

/-- Uniqueness of the gear `L`-polynomial from its prime-gear point counts. -/
theorem gearLPoly_unique (r : ℕ) (P : Polynomial ℤ)
    (hP : ∀ p : ℕ, p.Prime → P.eval (p : ℤ) = (Nat.card (Fin r → (ZMod p)ˣ) : ℤ)) :
    P = gearLPoly r := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime.image Nat.cast_injective.injOn)
  rintro _ ⟨p, hp, rfl⟩
  show P.eval (p : ℤ) = (gearLPoly r).eval (p : ℤ)
  rw [hP p hp, gearLPoly_eval_prime hp]

/-- Dimension of the `r`-generator closure space over `ℤ/p`. -/
theorem closure_rank {p : ℕ} (hp : p.Prime) (r : ℕ) :
    Module.finrank (ZMod p) (Fin r → ZMod p) = r := by
  have := Fact.mk hp
  exact Module.finrank_fin_fun (ZMod p)

/-- Every closed state returns to zero residue after `p` turns. -/
theorem zmod_closure_turn (p r : ℕ) (v : Fin r → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

/-- Gear rank equals hub vanishing order: `rank = ord_{X=1} L_r`. -/
theorem rank_eq_order {p : ℕ} (hp : p.Prime) (r : ℕ) :
    Module.finrank (ZMod p) (Fin r → ZMod p) = (gearLPoly r).rootMultiplicity 1 := by
  rw [closure_rank hp, gearLPoly_rootMultiplicity]

/-- Linear equivalence between the rank-`r` closure space and the `ord_{X=1} L_r`-axis space. -/
theorem rank_order_equiv (p r : ℕ) :
    Nonempty ((Fin r → ZMod p) ≃ₗ[ZMod p] (Fin ((gearLPoly r).rootMultiplicity 1) → ZMod p)) :=
  ⟨LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr (gearLPoly_rootMultiplicity r))⟩

/-- Complete algebraic BSD Gear Lifting bundle (`Ch2_MillenniumGearLifting.BSDGearLifting`). -/
structure BSDGearLifting (r : ℕ) : Prop where
  rank : ∀ p : ℕ, p.Prime → Module.finrank (ZMod p) (Fin r → ZMod p) = r
  closure_turn : ∀ (p : ℕ) (v : Fin r → ZMod p), p • v = 0
  count : ∀ p : ℕ, p.Prime → (gearLPoly r).eval (p : ℤ) = (Nat.card (Fin r → (ZMod p)ˣ) : ℤ)
  unique : ∀ P : Polynomial ℤ,
    (∀ p : ℕ, p.Prime → P.eval (p : ℤ) = (Nat.card (Fin r → (ZMod p)ˣ) : ℤ)) → P = gearLPoly r
  order : (gearLPoly r).rootMultiplicity 1 = r
  rank_eq_order : ∀ p : ℕ, p.Prime →
    Module.finrank (ZMod p) (Fin r → ZMod p) = (gearLPoly r).rootMultiplicity 1
  iso : ∀ p : ℕ,
    Nonempty ((Fin r → ZMod p) ≃ₗ[ZMod p] (Fin ((gearLPoly r).rootMultiplicity 1) → ZMod p))
  hub : Nonempty (ZMod 1 ≃+ OriginSpace) ∧ (0 < r → (gearLPoly r).eval 1 = 0)

theorem bsd_gear_lifting (r : ℕ) : BSDGearLifting r where
  rank _ hp := closure_rank hp r
  closure_turn p v := zmod_closure_turn p r v
  count _ hp := gearLPoly_eval_prime hp r
  unique := gearLPoly_unique r
  order := gearLPoly_rootMultiplicity r
  rank_eq_order _ hp := rank_eq_order hp r
  iso p := rank_order_equiv p r
  hub := ⟨⟨AddEquiv.refl _⟩, fun hr => by rw [gearLPoly_eval, sub_self, zero_pow hr.ne']⟩

/-- Complexification of `gearLPoly r` passes through the Zero-Gear Hub `remHom₅` at rank `r`
for every `r : ℕ` (`ThroughZeroGear (remHom₅ (fun s => (s - 1)^r) (fun _ => 1) r 1)`). -/
theorem gearLPoly_throughZeroGear_remHom5 (r : ℕ) :
    ThroughZeroGear (remHom₅ (fun s : ℂ => (s - 1) ^ r) (fun _ => 1) r 1) ∧
      analyticOrderAt (fun s : ℂ => (s - 1) ^ r) 1 = (r : ℕ∞) := by
  have hL : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r) 1 := by fun_prop
  have hlim : Tendsto (Rem₅ (fun s : ℂ => (s - 1) ^ r) (fun _ => 1) r 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : (s - 1) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hs)
    simp [Rem₅, div_self hne]
  obtain ⟨-, -, -, -, hord, hhub⟩ := bsd_hexa_reduction hL analyticAt_const one_ne_zero one_ne_zero hlim
  exact ⟨hhub, hord⟩

/-! ## 5. Classical Elliptic Curve BSD Exact Zero-Gear Cut (`Ch2_ClassicalDefs.Elliptic`) -/

namespace EllipticBSD

/-- Affine point count `#E_aff(𝔽_p)` for an integral Weierstrass model `E`. -/
def affineCount (E : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  Nat.card {P : ZMod p × ZMod p //
    P.2 ^ 2 + (E.a₁ : ZMod p) * P.1 * P.2 + (E.a₃ : ZMod p) * P.2 =
      P.1 ^ 3 + (E.a₂ : ZMod p) * P.1 ^ 2 + (E.a₄ : ZMod p) * P.1 + (E.a₆ : ZMod p)}

/-- Frobenius trace `a_p = p + 1 - #E(𝔽_p) = p - #E_aff(𝔽_p)`. -/
def ap (E : WeierstrassCurve ℤ) (p : ℕ) : ℤ := (p : ℤ) - (affineCount E p : ℤ)

/-- Local Euler factor inverse `1 - a_p p^{-s} + ε_p p^{1 - 2s}`. -/
def localFactor (E : WeierstrassCurve ℤ) (p : ℕ) (s : ℂ) : ℂ :=
  1 - (ap E p : ℂ) * (p : ℂ) ^ (-s) + if (p : ℤ) ∣ E.Δ then 0 else (p : ℂ) ^ (1 - 2 * s)

/-- Partial Euler product over primes below `N`. -/
def eulerPartial (E : WeierstrassCurve ℤ) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesBelow N, (localFactor E p s)⁻¹

/-- Entire analytic continuation of the Hasse–Weil `L`-function of `E`. -/
def IsLFunction (E : WeierstrassCurve ℤ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
    Filter.Tendsto (fun N : ℕ => eulerPartial E N s) Filter.atTop (nhds (L s))

/-- Analytic rank `r_an = ord_{s=1} L`. -/
def analyticRank (L : ℂ → ℂ) : ℕ∞ := analyticOrderAt L 1

/-- Algebraic Mordell–Weil rank `r_alg = rank_ℤ E(ℚ)`. -/
def algebraicRank (E : WeierstrassCurve ℤ) : ℕ :=
  Module.finrank ℤ (E.map (Int.castRingHom ℚ)).toAffine.Point

/-- Classical BSD rank statement `r_an = r_alg`. -/
def RankStatement (E : WeierstrassCurve ℤ) : Prop :=
  ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticRank L = (algebraicRank E : ℕ∞)

/-- **BSD Cut Reduction**: for any integral Weierstrass curve `E` with analytic `L`-function `L`,
analytic nonvanishing normalizer `V` at `1`, and nonzero leading constant `c`, factoring `remHom₅`
at `r = algebraicRank E` through the Zero-Gear Hub `X₀` implies `RankStatement E`. -/
theorem elliptic_rankStatement_of_throughZeroGear_remHom5
    (E : WeierstrassCurve ℤ) {L V : ℂ → ℂ} {c : ℂ}
    (hEL : IsLFunction E L) (hV : AnalyticAt ℂ V 1) (hc : c ≠ 0) (hV1 : V 1 ≠ 0)
    (hhub : ThroughZeroGear (remHom₅ L V (algebraicRank E) c)) :
    RankStatement E := by
  have hLan : AnalyticAt ℂ L 1 := hEL.1.analyticAt 1
  exact ⟨L, hEL, ((bsd_remHom5_iff hLan hV hc hV1).mp hhub).1⟩

/-- **Exact Classical Rank-BSD ↔ Zero-Gear Hub Cut Equivalence**:
for every integral Weierstrass curve `E / ℚ`, the classical BSD rank statement holds iff `E`
admits an entire `L`-function `L` and nonzero leading constant `c` whose cancellation homomorphism
`remHom₅ L (fun _ => 1) (algebraicRank E) c` factors through the Zero-Gear Hub `X₀ = ℤ₁`. -/
theorem elliptic_rankStatement_iff_exists_throughZeroGear_remHom5 (E : WeierstrassCurve ℤ) :
    RankStatement E ↔
      ∃ L : ℂ → ℂ, IsLFunction E L ∧ ∃ c : ℂ, c ≠ 0 ∧
        ThroughZeroGear (remHom₅ L (fun _ => 1) (algebraicRank E) c) := by
  constructor
  · rintro ⟨L, hEL, hrank⟩
    have hLan : AnalyticAt ℂ L 1 := hEL.1.analyticAt 1
    obtain ⟨U, hU, hU1, hfac⟩ := hLan.analyticOrderAt_eq_natCast.mp hrank
    refine ⟨L, hEL, U 1, hU1, ?_⟩
    rw [remHom₅, residueHom_through_iff, QuotientAddGroup.eq_zero_iff]
    show Tendsto (Rem₅ L (fun _ => 1) (algebraicRank E) (U 1)) (𝓝[≠] (1 : ℂ)) (𝓝 0)
    have hpow : ∀ s : ℂ, s ≠ 1 → (s - 1) ^ algebraicRank E ≠ 0 := fun s hs =>
      pow_ne_zero _ (sub_ne_zero.mpr hs)
    have hlim : Tendsto (fun s => U s - U 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      simpa using (hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const (U 1)
    refine hlim.congr' ?_
    filter_upwards [hfac.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hne
    simp only [Rem₅, mul_one]
    rw [hs, smul_eq_mul, mul_div_cancel_left₀ _ (hpow s hne)]
  · rintro ⟨L, hEL, c, hc, hhub⟩
    exact elliptic_rankStatement_of_throughZeroGear_remHom5 E hEL analyticAt_const hc one_ne_zero hhub

end EllipticBSD

end Gear.BSDBridge
